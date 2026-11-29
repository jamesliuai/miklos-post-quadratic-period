module

public import Mathlib.Tactic

@[expose] public section

namespace MiklosPost.GeneralFinite

def bit (b : Bool) : ℕ := if b then 1 else 0

/-- A pointwise nondecreasing sum of two flags under permutations cannot
strictly increase anywhere on a finite set. -/
theorem pair_balance {K : Type*} [Fintype K]
    (U V : Equiv.Perm K) (u v : K → Bool)
    (h : ∀ x, bit (u x) + bit (v x) ≤ bit (u (V x)) + bit (v (U x))) :
    ∀ x, bit (u x) + bit (v x) = bit (u (V x)) + bit (v (U x)) := by
  classical
  have hu : (∑ x : K, bit (u (V x))) = ∑ x : K, bit (u x) := Equiv.sum_comp V (fun x => bit (u x))
  have hv : (∑ x : K, bit (v (U x))) = ∑ x : K, bit (v x) := Equiv.sum_comp U (fun x => bit (v x))
  have he : (∑ x : K, (bit (u x) + bit (v x))) =
      ∑ x : K, (bit (u (V x)) + bit (v (U x))) := by
    simp only [Finset.sum_add_distrib, hu, hv]
  have hh := (Finset.sum_eq_sum_iff_of_le (fun x (_ : x ∈ Finset.univ) => h x)).mp he
  intro x
  exact hh x (Finset.mem_univ x)

/-- A forward-invariant subset of a finite permutation is also backward-invariant. -/
theorem stable_iff {K : Type*} [Finite K] (W : Equiv.Perm K)
    (P : K → Prop) (h : ∀ x, P x → P (W x)) : ∀ x, P (W x) ↔ P x := by
  let f : {x // P x} → {x // P x} := fun x => ⟨W x.val, h x.val x.property⟩
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact W.injective (congrArg Subtype.val he)
  have hs := Finite.surjective_of_injective hi
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := hs ⟨W x,hx⟩
    have he : y.val = x := W.injective (congrArg Subtype.val hy)
    exact he ▸ y.property
  · exact h x

def UniformOrbit {K : Type*} (W : Equiv.Perm K) (w : K → Bool) (x : K) : Prop :=
  ∀ n : ℕ, w ((W^n) x) = true

theorem uniform_zero {K : Type*} (W : Equiv.Perm K) (w : K → Bool) {x : K}
    (h : UniformOrbit W w x) : w x = true := by simpa using h 0

theorem uniform_pow {K : Type*} (W : Equiv.Perm K) (w : K → Bool) {x : K}
    (h : UniformOrbit W w x) (n : ℕ) : UniformOrbit W w ((W^n) x) := by
  intro m
  simpa only [pow_add, Equiv.Perm.mul_apply] using h (m+n)

theorem uniform_step {K : Type*} (W : Equiv.Perm K) (w : K → Bool) {x : K}
    (h : UniformOrbit W w x) : UniformOrbit W w (W x) := by
  simpa using uniform_pow W w h 1

/-- On a uniform W-orbit, any flag whose true value propagates forward
along W must in fact be constant around that orbit. -/
theorem flag_constant_on_uniform {K : Type*} [Finite K]
    (W : Equiv.Perm K) (u w : K → Bool)
    (hprop : ∀ x, u x = true → w x = true → u (W x) = true)
    {x : K} (hx : UniformOrbit W w x) : u (W x) = u x := by
  let P : K → Prop := fun y => UniformOrbit W w y ∧ u y = true
  have hstable : ∀ y, P y → P (W y) := by
    intro y hy
    exact ⟨uniform_step W w hy.1, hprop y hy.2 (uniform_zero W w hy.1)⟩
  have hi := stable_iff W P hstable x
  have hh : u (W x) = true ↔ u x = true := by
    constructor
    · intro hu
      exact (hi.mp ⟨uniform_step W w hx,hu⟩).2
    · intro hu
      exact hprop x hu (uniform_zero W w hx)
  cases h₁ : u (W x) <;> cases h₂ : u x <;> simp_all

/-- The all-short orbit of one snake is invariant under another snake.
The two hypotheses are local square rules, supplied by the NOR geometry. -/
theorem uniform_invariant {K : Type*} [Finite K]
    (U W : Equiv.Perm K) (u w : K → Bool)
    (hprop : ∀ x, u x = true → w x = true → u (W x) = true)
    (hsquare : ∀ x, w x = true → u (W x) = u x →
      w (U x) = true ∧ U (W x) = W (U x))
    {x : K} (hx : UniformOrbit W w x) : UniformOrbit W w (U x) := by
  have hsq : ∀ y, UniformOrbit W w y →
      w (U y) = true ∧ U (W y) = W (U y) := by
    intro y hy
    exact hsquare y (uniform_zero W w hy) (flag_constant_on_uniform W u w hprop hy)
  have hcomm : ∀ n : ℕ, (W^n) (U x) = U ((W^n) x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      rw [← (hsq ((W^n) x) (uniform_pow W w hx n)).2]
      rfl
  intro n
  rw [hcomm]
  exact (hsq ((W^n) x) (uniform_pow W w hx n)).1

#print axioms pair_balance
#print axioms stable_iff
#print axioms uniform_invariant

end MiklosPost.GeneralFinite
