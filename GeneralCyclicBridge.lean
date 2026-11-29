module

public import SeedBridge
public import GeneralConnected
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace MiklosPost.GeneralCyclicBridge

open GeneralConnected

/-- The sampled word on the actual cyclic group, in winning-bit convention. -/
def cyclicWord (p : ℕ) (v : ℕ → Bool) (x : ZMod p) : Bool := v x.val

lemma cyclicWord_natCast (p : ℕ) (v : ℕ → Bool) (n : ℕ) :
    cyclicWord p v (n : ZMod p)=liftWord p v n := by
  simp only [cyclicWord,liftWord,ZMod.val_natCast]

lemma cyclicWord_intCast (p : ℕ) [NeZero p] (v : ℕ → Bool) (n : ℤ) :
    cyclicWord p v (n : ZMod p)=integerLift p v n := by
  have he := congrArg Int.toNat (ZMod.val_intCast (n := p) n)
  simp only [Int.toNat_natCast] at he
  simp only [cyclicWord,integerLift,he]

lemma nand_false_iff (x y z : Bool) :
    nand3 x y z=false ↔ x≠false ∧ y≠false ∧ z≠false := by
  cases x <;> cases y <;> cases z <;> decide

/-- The exact original recurrence on the finite cyclic group. -/
def cyclicConfig (A : Moves) (p : ℕ) (hp : 0<p) (v : ℕ → Bool)
    (hv : CyclicValid A p v) : Config (ZMod p) where
  a := A.a
  b := A.b
  c := A.c
  L x := cyclicWord p v x=false
  rule x := by
    letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
    have hr := cyclic_to_integer A p hp v hv (x.val : ℤ)
    have he : cyclicWord p v x = nand3 (cyclicWord p v (x-(A.a:ZMod p)))
        (cyclicWord p v (x-(A.b:ZMod p))) (cyclicWord p v (x-(A.c:ZMod p))) := by
      simpa only [← cyclicWord_intCast, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val] using hr
    change cyclicWord p v x=false ↔ cyclicWord p v (x-(A.a:ZMod p))≠false ∧
      cyclicWord p v (x-(A.b:ZMod p))≠false ∧ cyclicWord p v (x-(A.c:ZMod p))≠false
    rw [he,nand_false_iff]

@[simp] lemma cyclicConfig_L (A : Moves) (p : ℕ) (hp : 0<p) (v : ℕ → Bool)
    (hv : CyclicValid A p v) (x : ZMod p) :
    (cyclicConfig A p hp v hv).L x ↔ cyclicWord p v x=false := Iff.rfl

lemma cyclicConfig_generation (A : Moves) (hg : Nat.gcd (Nat.gcd A.a A.b) A.c=1)
    (p : ℕ) (hp : 0<p) (v : ℕ → Bool) (hv : CyclicValid A p v) :
    ∀ q : ZMod p, ∃ r s t : ℤ,
      q=r • (cyclicConfig A p hp v hv).a+s • (cyclicConfig A p hp v hv).b+
        t • (cyclicConfig A p hp v hv).c :=
  zmod_generation A.a A.b A.c p hg

/-- A translation preserving losing residues must be zero when p is the least
positive eventual period of the exact sampled tail. -/
theorem word_translation_eq_zero (p : ℕ) (hp : 0<p) (v : ℕ → Bool)
    (w : ℕ → Bool) (N : ℕ)
    (htail : ∀ i, liftWord p v i=w (N+i))
    (hmin : LeastEventuallyPeriodic w p)
    (δ : ZMod p)
    (hzero : ∀ x, cyclicWord p v (x+δ)=false ↔ cyclicWord p v x=false) : δ=0 := by
  classical
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hword : ∀ x, cyclicWord p v (x+δ)=cyclicWord p v x := by
    intro x
    have h := hzero x
    cases h₁ : cyclicWord p v (x+δ) <;> cases h₂ : cyclicWord p v x <;> simp_all
  by_contra hδ
  have hq : 0<δ.val := Nat.pos_of_ne_zero (fun h => hδ ((ZMod.val_eq_zero δ).mp h))
  have hcast : (δ.val : ZMod p)=δ := ZMod.natCast_zmod_val δ
  have hper : ∀ n, liftWord p v (n+δ.val)=liftWord p v n := by
    intro n
    have h := hword (n : ZMod p)
    rw [← hcast, ← Nat.cast_add] at h
    simpa only [cyclicWord_natCast] using h
  have hev : EventuallyPeriodic w δ.val := by
    refine ⟨hq,N,?_⟩
    intro n hn
    have h := hper (n-N)
    rw [htail,htail] at h
    simpa only [show N+(n-N+δ.val)=n+δ.val by omega,
      show N+(n-N)=n by omega] using h
  have hbound := hmin.2 δ.val hev
  have hlt := ZMod.val_lt δ
  omega

/-- Config-level form of primitive translation rigidity. -/
theorem translation_period_eq_zero (A : Moves) (p : ℕ) (hp : 0<p)
    (v : ℕ → Bool) (hv : CyclicValid A p v)
    (w : ℕ → Bool) (N : ℕ) (htail : ∀ i, liftWord p v i=w (N+i))
    (hmin : LeastEventuallyPeriodic w p) (δ : ZMod p)
    (hzero : ∀ x, (cyclicConfig A p hp v hv).L (x+δ) ↔
      (cyclicConfig A p hp v hv).L x) : δ=0 :=
  word_translation_eq_zero p hp v w N htail hmin δ hzero

abbrev Zero {G : Type*} [AddCommGroup G] (C : Config G) := {x : G // C.L x}

/-- A zero permutation acting as a fixed translation preserves the whole zero set. -/
lemma perm_translation_iff {G : Type*} [AddCommGroup G] (C : Config G)
    (P : Equiv.Perm (Zero C)) (δ : G)
    (hP : ∀ x, (P x).val=x.val+δ) : ∀ x, C.L (x+δ) ↔ C.L x := by
  intro x
  constructor
  · intro h
    let q : Zero C := ⟨x+δ,h⟩
    let z := P.symm q
    have hh := hP z
    have hPz : P z=q := P.apply_symm_apply q
    rw [hPz] at hh
    have hz : z.val=x := by
      dsimp [q] at hh
      exact (add_right_cancel hh).symm
    simpa only [hz] using z.property
  · intro h
    let z : Zero C := ⟨x,h⟩
    have hh := (P z).property
    rw [hP] at hh
    exact hh

/-- The rigidity premise required by the rectangular-stabilizer lemma follows
from the original least eventual period and the exact sampled tail. -/
theorem cyclic_permutation_rigid (A : Moves) (p : ℕ) (hp : 0<p)
    (v : ℕ → Bool) (hv : CyclicValid A p v)
    (w : ℕ → Bool) (N : ℕ) (htail : ∀ i, liftWord p v i=w (N+i))
    (hmin : LeastEventuallyPeriodic w p)
    (P : Equiv.Perm (Zero (cyclicConfig A p hp v hv))) (δ : ZMod p)
    (hP : ∀ x, (P x).val=x.val+δ) : P=1 := by
  have hδ := translation_period_eq_zero A p hp v hv w N htail hmin δ
    (perm_translation_iff (cyclicConfig A p hp v hv) P δ hP)
  apply Equiv.ext
  intro x
  apply Subtype.ext
  simpa only [hδ, add_zero, Equiv.Perm.one_apply] using hP x

#print axioms cyclicConfig
#print axioms cyclicConfig_generation
#print axioms word_translation_eq_zero
#print axioms translation_period_eq_zero
#print axioms cyclic_permutation_rigid
end MiklosPost.GeneralCyclicBridge
