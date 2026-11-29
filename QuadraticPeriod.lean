module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
Exact formalization of Miklós--Post Conjecture 4.

Indices 0,...,c-1 represent the paper's seed indices -c,...,-1.
The generated sequence from index c represents the paper's n >= 0.
Adding/removing this finite prefix does not change eventual periods.
-/
namespace MiklosPost

structure Moves where
  a : ℕ
  b : ℕ
  c : ℕ
  positive : 0 < a
  ab : a < b
  bc : b < c

def nand3 (x y z : Bool) : Bool := !(x && y && z)

def Valid (A : Moves) (w : ℕ → Bool) : Prop :=
  ∀ n, A.c ≤ n → w n = nand3 (w (n - A.a)) (w (n - A.b)) (w (n - A.c))

def play (A : Moves) (S : Fin A.c → Bool) (n : ℕ) : Bool :=
  if h : n < A.c then S ⟨n, h⟩
  else nand3 (play A S (n - A.a)) (play A S (n - A.b)) (play A S (n - A.c))
termination_by n
decreasing_by all_goals have := A.positive; have := A.ab; have := A.bc; omega

theorem play_seed (A : Moves) (S : Fin A.c → Bool) (n : Fin A.c) :
    play A S n = S n := by
  rw [play]
  simp [n.isLt]

theorem play_valid (A : Moves) (S : Fin A.c → Bool) : Valid A (play A S) := by
  intro n hn
  rw [play]
  simp [Nat.not_lt.mpr hn]

theorem valid_eq_play (A : Moves) (w : ℕ → Bool) (hw : Valid A w) :
    ∀ n, w n = play A (fun i => w i) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [play]
    split_ifs with hn
    · rfl
    · rw [hw n (Nat.le_of_not_gt hn)]
      have ha := A.positive
      have hab := A.ab
      have hbc := A.bc
      rw [ih (n - A.a) (by omega), ih (n - A.b) (by omega),
        ih (n - A.c) (by omega)]

def EventuallyPeriodic (w : ℕ → Bool) (p : ℕ) : Prop :=
  0 < p ∧ ∃ N, ∀ n, N ≤ n → w (n + p) = w n

def LeastEventuallyPeriodic (w : ℕ → Bool) (p : ℕ) : Prop :=
  EventuallyPeriodic w p ∧ ∀ q, EventuallyPeriodic w q → p ≤ q

/-- Removing any finite prefix preserves precisely the eventual periods. -/
theorem eventuallyPeriodic_drop_iff (w : ℕ → Bool) (k p : ℕ) :
    EventuallyPeriodic (fun n => w (n + k)) p ↔ EventuallyPeriodic w p := by
  constructor
  · rintro ⟨hp, N, hN⟩
    refine ⟨hp, N + k, ?_⟩
    intro n hn
    have h := hN (n - k) (by omega)
    simpa only [show n - k + p + k = n + p by omega,
      show n - k + k = n by omega] using h
  · rintro ⟨hp, N, hN⟩
    refine ⟨hp, N, ?_⟩
    intro n hn
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hN (n + k) (by omega)

theorem leastEventuallyPeriodic_drop_iff (w : ℕ → Bool) (k p : ℕ) :
    LeastEventuallyPeriodic (fun n => w (n + k)) p ↔ LeastEventuallyPeriodic w p := by
  simp only [LeastEventuallyPeriodic, eventuallyPeriodic_drop_iff]

/-- The paper's winning indicator at heap n >= 0. -/
def paperPlay (A : Moves) (S : Fin A.c → Bool) (n : ℕ) : Bool :=
  play A S (n + A.c)

/-- The published conjecture, with the least positive eventual period. -/
def Conjecture4 : Prop :=
  ∀ A : Moves, Nat.gcd (Nat.gcd A.a A.b) A.c = 1 →
    ∀ S : Fin A.c → Bool,
      ∃ p, LeastEventuallyPeriodic (play A S) p ∧ p < A.c ^ 2

/-- Literal nonnegative-heap formulation; the preceding conjecture is equivalent. -/
def PublishedConjecture4 : Prop :=
  ∀ A : Moves, Nat.gcd (Nat.gcd A.a A.b) A.c = 1 →
    ∀ S : Fin A.c → Bool,
      ∃ p, LeastEventuallyPeriodic (paperPlay A S) p ∧ p < A.c ^ 2

theorem conjecture4_iff_published : Conjecture4 ↔ PublishedConjecture4 := by
  constructor
  · intro h A hg S
    obtain ⟨p, hp, hb⟩ := h A hg S
    exact ⟨p, (leastEventuallyPeriodic_drop_iff (play A S) A.c p).mpr hp, hb⟩
  · intro h A hg S
    obtain ⟨p, hp, hb⟩ := h A hg S
    exact ⟨p, (leastEventuallyPeriodic_drop_iff (play A S) A.c p).mp hp, hb⟩

theorem least_exists_of_period {w : ℕ → Bool} {q : ℕ}
    (hq : EventuallyPeriodic w q) :
    ∃ p, LeastEventuallyPeriodic w p ∧ p ≤ q := by
  classical
  let hex : ∃ p, EventuallyPeriodic w p := ⟨q, hq⟩
  exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun r hr => Nat.find_min' hex hr⟩,
    Nat.find_min' hex hq⟩

/-- Eliminating explicit seed notation loses no sequences or periods. -/
theorem conjecture4_iff_valid : Conjecture4 ↔
    ∀ A : Moves, Nat.gcd (Nat.gcd A.a A.b) A.c = 1 →
      ∀ w, Valid A w → ∃ p, EventuallyPeriodic w p ∧ p < A.c ^ 2 := by
  constructor
  · intro h A hg w hw
    obtain ⟨p, hp, hb⟩ := h A hg (fun i => w i)
    have heq : w = play A (fun i => w i) := funext (valid_eq_play A w hw)
    exact ⟨p, heq ▸ hp.1, hb⟩
  · intro h A hg S
    obtain ⟨q, hq, hb⟩ := h A hg (play A S) (play_valid A S)
    obtain ⟨p, hp, hpq⟩ := least_exists_of_period hq
    exact ⟨p, hp, lt_of_le_of_lt hpq hb⟩

/-- A period valid from index zero remains valid after any number of periods. -/
theorem repeat_period {w : ℕ → Bool} {p : ℕ}
    (hp : ∀ n, w (n + p) = w n) (n k : ℕ) : w (n + k * p) = w n := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa [Nat.succ_mul, Nat.add_assoc] using (hp (n + k * p)).trans ih

/-- Eventual periods of a purely periodic word are already global periods. -/
theorem eventual_is_global {w : ℕ → Bool} {p q : ℕ}
    (hp : 0 < p) (hper : ∀ n, w (n + p) = w n)
    (hq : EventuallyPeriodic w q) : ∀ n, w (n + q) = w n := by
  obtain ⟨_, N, hN⟩ := hq
  intro n
  have hbig : N ≤ n + N * p := by nlinarith
  have hh := hN (n + N * p) hbig
  have hl := repeat_period hper (n + q) N
  have hr := repeat_period hper n N
  rw [show n + N * p + q = n + q + N * p by omega, hl, hr] at hh
  exact hh

/-- A finite cyclic witness need only refute all periods below the bound.
    It need not claim that its supplied length is the least period. -/
theorem refute_of_periodic_witness (A : Moves)
    (hg : Nat.gcd (Nat.gcd A.a A.b) A.c = 1)
    (w : ℕ → Bool) (hw : Valid A w)
    (p : ℕ) (hp : 0 < p) (hper : ∀ n, w (n + p) = w n)
    (hsmall : ∀ q, 0 < q → q < A.c ^ 2 → ∃ n, w (n + q) ≠ w n) :
    ¬ Conjecture4 := by
  intro h
  obtain ⟨q, hq, hb⟩ := conjecture4_iff_valid.mp h A hg w hw
  obtain ⟨n, hn⟩ := hsmall q hq.1 hb
  exact hn (eventual_is_global hp hper hq n)

#print axioms play_valid
#print axioms valid_eq_play
#print axioms conjecture4_iff_valid
#print axioms refute_of_periodic_witness

/-- A finite word, extended periodically. Only v 0,...,v (p-1) are inspected. -/
def liftWord (p : ℕ) (v : ℕ → Bool) (n : ℕ) : Bool := v (n % p)

theorem liftWord_period (p : ℕ) (v : ℕ → Bool) (n : ℕ) :
    liftWord p v (n + p) = liftWord p v n := by
  simp [liftWord, Nat.add_mod]

theorem liftWord_mod_shift (p : ℕ) (v : ℕ → Bool) (n k : ℕ) :
    liftWord p v (n % p + k) = liftWord p v (n + k) := by
  simp [liftWord, Nat.add_mod]

/-- A finite collection of local NAND checks; all shifts are nonnegative. -/
def CyclicValid (A : Moves) (p : ℕ) (v : ℕ → Bool) : Prop :=
  ∀ i : Fin p,
    liftWord p v (i.val + A.c) =
      nand3 (liftWord p v (i.val + (A.c - A.a)))
        (liftWord p v (i.val + (A.c - A.b))) (liftWord p v i.val)

theorem cyclic_valid (A : Moves) (p : ℕ) (hp : 0 < p) (v : ℕ → Bool)
    (hv : CyclicValid A p v) : Valid A (liftWord p v) := by
  intro n hn
  have h := hv ⟨(n - A.c) % p, Nat.mod_lt _ hp⟩
  change liftWord p v ((n - A.c) % p + A.c) =
    nand3 (liftWord p v ((n - A.c) % p + (A.c - A.a)))
      (liftWord p v ((n - A.c) % p + (A.c - A.b)))
      (liftWord p v ((n - A.c) % p)) at h
  rw [liftWord_mod_shift, liftWord_mod_shift, liftWord_mod_shift] at h
  have hab := A.ab
  have hbc := A.bc
  simpa only [show n - A.c + A.c = n by omega,
    show n - A.c + (A.c - A.a) = n - A.a by omega,
    show n - A.c + (A.c - A.b) = n - A.b by omega,
    liftWord, Nat.mod_mod] using h

/-- Reusable finite-certificate checker soundness.
    'bad q' records a mismatch refuting shift q. Certificate generation is
    untrusted; the recurrence checks and mismatches must be proved in Lean. -/
theorem refute_of_cyclic_certificate (A : Moves)
    (hg : Nat.gcd (Nat.gcd A.a A.b) A.c = 1)
    (p : ℕ) (hp : 0 < p) (v : ℕ → Bool)
    (hv : CyclicValid A p v)
    (bad : Fin (A.c ^ 2) → Fin p)
    (hbad : ∀ q : Fin (A.c ^ 2), 0 < q.val →
      liftWord p v ((bad q).val + q.val) ≠ liftWord p v (bad q).val) :
    ¬ Conjecture4 := by
  apply refute_of_periodic_witness A hg (liftWord p v)
    (cyclic_valid A p hp v hv) p hp (liftWord_period p v)
  intro q hq hb
  exact ⟨(bad ⟨q, hb⟩).val, hbad ⟨q, hb⟩ hq⟩

#print axioms cyclic_valid
#print axioms refute_of_cyclic_certificate

/-- Boolean CNF for losing indicators: independence and oriented coverage. -/
theorem losing_cnf (o x y z : Bool) :
    o = !(x || y || z) ↔
    (o = false ∨ x = false) ∧ (o = false ∨ y = false) ∧
    (o = false ∨ z = false) ∧
    (o = true ∨ x = true ∨ y = true ∨ z = true) := by
  cases o <;> cases x <;> cases y <;> cases z <;> decide

theorem winning_to_losing (x y z : Bool) :
    !(nand3 x y z) = !(!x || !y || !z) := by
  cases x <;> cases y <;> cases z <;> decide

#print axioms conjecture4_iff_published
#print axioms losing_cnf
#print axioms winning_to_losing

end MiklosPost
