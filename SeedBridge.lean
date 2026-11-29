module

public import QuadraticPeriod
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

namespace MiklosPost

/-- Equality of full length-c windows propagates forever. -/
theorem equal_windows_propagate (A : Moves) (w : ℕ → Bool) (hw : Valid A w)
    (m n : ℕ) (hwin : ∀ i, i < A.c → w (m+i) = w (n+i)) :
    ∀ k, w (m+k) = w (n+k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < A.c
    · exact hwin k hk
    · have ha := A.positive
      have hab := A.ab
      have hbc := A.bc
      rw [hw (m+k) (by omega), hw (n+k) (by omega)]
      rw [show m+k-A.a=m+(k-A.a) by omega,
        show n+k-A.a=n+(k-A.a) by omega,
        show m+k-A.b=m+(k-A.b) by omega,
        show n+k-A.b=n+(k-A.b) by omega,
        show m+k-A.c=m+(k-A.c) by omega,
        show n+k-A.c=n+(k-A.c) by omega,
        ih (k-A.a) (by omega), ih (k-A.b) (by omega), ih (k-A.c) (by omega)]

/-- Pigeonhole proof of eventual periodicity, for every seed. -/
theorem valid_eventually_periodic (A : Moves) (w : ℕ → Bool) (hw : Valid A w) :
    ∃ p, EventuallyPeriodic w p := by
  classical
  let state : ℕ → (Fin A.c → Bool) := fun n i => w (n+i.val)
  obtain ⟨m,n,hmn,heq⟩ := Finite.exists_ne_map_eq_of_infinite state
  have aux : ∀ m n, m < n → state m = state n → ∃ p, EventuallyPeriodic w p := by
    intro m n hlt heq
    have he : ∀ k, w (m+k) = w (n+k) := by
      apply equal_windows_propagate A w hw m n
      intro i hi
      exact congrFun heq ⟨i,hi⟩
    refine ⟨n-m, by omega, m, ?_⟩
    intro k hk
    have h := he (k-m)
    simpa only [show m+(k-m)=k by omega,
      show n+(k-m)=k+(n-m) by omega] using h.symm
  rcases lt_or_gt_of_ne hmn with h | h
  · exact aux m n h heq
  · exact aux n m h heq.symm

theorem play_eventually_periodic (A : Moves) (S : Fin A.c → Bool) :
    ∃ p, EventuallyPeriodic (play A S) p :=
  valid_eventually_periodic A (play A S) (play_valid A S)

/-- A globally periodic natural sequence equals its reduction modulo p. -/
theorem global_period_mod (w : ℕ → Bool) (p : ℕ)
    (hp : ∀ n, w (n+p)=w n) (n : ℕ) : w (n % p) = w n := by
  have h := repeat_period hp (n % p) (n / p)
  have he : n % p + (n / p)*p = n := by
    simpa [Nat.mul_comm] using Nat.mod_add_div n p
  rw [he] at h
  exact h.symm

/-- Any eventual cycle supplies exactly the finite recurrence certificate.
The shift N+c ensures that every queried predecessor lies in the tail. -/
theorem eventual_to_cyclic (A : Moves) (w : ℕ → Bool) (hw : Valid A w)
    (p : ℕ) (hp : EventuallyPeriodic w p) :
    ∃ N, CyclicValid A p (fun i => w (N+i)) ∧
      ∀ i, liftWord p (fun j => w (N+j)) i = w (N+i) := by
  obtain ⟨hp, N, hN⟩ := hp
  let M := N + A.c
  have ht : ∀ i, w (M+(i+p))=w (M+i) := by
    intro i
    simpa only [Nat.add_assoc] using hN (M+i) (by dsimp [M]; omega)
  have hm : ∀ i, liftWord p (fun j => w (M+j)) i = w (M+i) := by
    intro i
    exact global_period_mod (fun j => w (M+j)) p ht i
  refine ⟨M, ?_, hm⟩
  intro i
  rw [hm,hm,hm,hm,hw (M+(i.val+A.c)) (by omega)]
  have hab := A.ab
  have hbc := A.bc
  congr 1 <;> congr 1 <;> omega

/-- A finite word extended to both positive and negative integers. -/
def integerLift (p : ℕ) (v : ℕ → Bool) (n : ℤ) : Bool :=
  v (n % (p : ℤ)).toNat

@[simp] theorem integerLift_nat (p : ℕ) (v : ℕ → Bool) (n : ℕ) :
    integerLift p v n = liftWord p v n := by
  unfold integerLift liftWord
  rw [← Int.natCast_emod]
  rfl

theorem integerLift_mod_shift (p : ℕ) (v : ℕ → Bool) (n k : ℤ) :
    integerLift p v (n % p + k) = integerLift p v (n+k) := by
  simp [integerLift, Int.add_emod]

theorem integerLift_period (p : ℕ) (v : ℕ → Bool) :
    Function.Periodic (integerLift p v) (p : ℤ) := by
  intro n
  simp [integerLift, Int.add_emod]

/-- The cyclic certificate gives the original recurrence at every integer. -/
theorem cyclic_to_integer (A : Moves) (p : ℕ) (hp : 0 < p) (v : ℕ → Bool)
    (hv : CyclicValid A p v) (n : ℤ) :
    integerLift p v n = nand3 (integerLift p v (n-A.a))
      (integerLift p v (n-A.b)) (integerLift p v (n-A.c)) := by
  let r := ((n-A.c) % (p:ℤ)).toNat
  have hpz : (0:ℤ) < p := by exact_mod_cast hp
  have hr0 : 0 ≤ (n-A.c) % (p:ℤ) := Int.emod_nonneg _ (by omega)
  have hrcast : (r:ℤ) = (n-A.c) % (p:ℤ) := Int.toNat_of_nonneg hr0
  have hr : r < p := by
    have hh := Int.emod_lt_of_pos (n-A.c) hpz
    omega
  have h := hv ⟨r,hr⟩
  change liftWord p v (r+A.c) = nand3 (liftWord p v (r+(A.c-A.a)))
    (liftWord p v (r+(A.c-A.b))) (liftWord p v r) at h
  rw [← integerLift_nat, ← integerLift_nat, ← integerLift_nat, ← integerLift_nat] at h
  have hab := A.ab
  have hbc := A.bc
  simp only [Nat.cast_add, Nat.cast_sub (show A.a ≤ A.c by omega),
    Nat.cast_sub (show A.b ≤ A.c by omega), hrcast,
    integerLift_mod_shift] at h
  have hm : integerLift p v ((n-A.c) % p) = integerLift p v (n-A.c) := by
    simp [integerLift]
  rw [hm] at h
  have h₁ : n-(A.c:ℤ)+(A.c:ℤ)=n := by omega
  have h₂ : n-(A.c:ℤ)+((A.c:ℤ)-(A.a:ℤ))=n-A.a := by omega
  have h₃ : n-(A.c:ℤ)+((A.c:ℤ)-(A.b:ℤ))=n-A.b := by omega
  simpa only [h₁,h₂,h₃] using h

/-- An integer period of an eventual cycle is an eventual period of the seed play. -/
theorem integer_period_to_eventual (w : ℕ → Bool) (p q N : ℕ)
    (v : ℕ → Bool) (hq : 0 < q)
    (htail : ∀ i, liftWord p v i = w (N+i))
    (hper : Function.Periodic (integerLift p v) (q:ℤ)) :
    EventuallyPeriodic w q := by
  refine ⟨hq, N, ?_⟩
  intro n hn
  have hh := hper ((n-N):ℕ)
  have he : (((n-N):ℕ):ℤ) + (q:ℤ) = ((n-N+q:ℕ):ℤ) := by omega
  rw [he, integerLift_nat, integerLift_nat, htail, htail] at hh
  simpa only [show N+(n-N+q)=n+q by omega, show N+(n-N)=n by omega] using hh

/-- Exact cyclic formulation of the original conjecture, with no extra
restriction on seeds, preperiods, or pairwise coprimality. -/
theorem conjecture4_iff_cyclic : Conjecture4 ↔
    ∀ (A : Moves), Nat.gcd (Nat.gcd A.a A.b) A.c = 1 →
      ∀ (p : ℕ), 0 < p → ∀ v : ℕ → Bool, CyclicValid A p v →
        ∃ q, 0 < q ∧ q < A.c^2 ∧
          ∀ n, liftWord p v (n+q) = liftWord p v n := by
  constructor
  · intro h A hg p hp v hv
    obtain ⟨q,hq,hb⟩ := conjecture4_iff_valid.mp h A hg (liftWord p v)
      (cyclic_valid A p hp v hv)
    exact ⟨q,hq.1,hb,eventual_is_global hp (liftWord_period p v) hq⟩
  · intro h
    apply conjecture4_iff_valid.mpr
    intro A hg w hw
    obtain ⟨p,hp⟩ := valid_eventually_periodic A w hw
    obtain ⟨N,hv,htail⟩ := eventual_to_cyclic A w hw p hp
    obtain ⟨q,hq,hb,hper⟩ := h A hg p hp.1 (fun i => w (N+i)) hv
    refine ⟨q, ⟨hq,N,?_⟩, hb⟩
    intro n hn
    have hh := hper (n-N)
    rw [htail,htail] at hh
    simpa only [show N+(n-N+q)=n+q by omega,
      show N+(n-N)=n by omega] using hh

#print axioms valid_eventually_periodic
#print axioms play_eventually_periodic
#print axioms eventual_to_cyclic
#print axioms cyclic_to_integer
#print axioms integer_period_to_eventual
#print axioms conjecture4_iff_cyclic

end MiklosPost
