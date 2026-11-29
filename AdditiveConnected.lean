module

public import AdditiveLocal

@[expose] public section

namespace MiklosPost.Additive
namespace Config

/-- A label on zero sites that is invariant along either possible snake step. -/
structure LabelInvariant {α : Type*} (C : Config) (f : ℤ → ℤ → α) : Prop where
  s_short : ∀ {x y}, C.L x y → C.L (x+2) y → f x y = f (x+2) y
  s_long : ∀ {x y}, C.L x y → C.L (x+2) (y+1) → f x y = f (x+2) (y+1)
  t_short : ∀ {x y}, C.L x y → C.L x (y+2) → f x y = f x (y+2)
  t_long : ∀ {x y}, C.L x y → C.L (x+1) (y+2) → f x y = f (x+1) (y+2)

/-- Choose a covering zero in a fixed order and give its label to the point. -/
noncomputable def coverLabel {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    (x y : ℤ) : α := by
  classical
  exact if C.L x y then f x y else if C.L (x-1) y then f (x-1) y
    else if C.L x (y-1) then f x (y-1) else f (x-1) (y-1)

lemma coverLabel_zero {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    {x y : ℤ} (h : C.L x y) : C.coverLabel f x y = f x y := by
  classical
  simp [coverLabel, h]

/-- All four points covered by a zero have that zero's label. The only
potential competing zero is the opposite diagonal, and the snakes merge it. -/
lemma coverLabel_tile {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    (hf : C.LabelInvariant f) {x y : ℤ} (h : C.L x y) :
    C.coverLabel f x y = f x y ∧
    C.coverLabel f (x+1) y = f x y ∧
    C.coverLabel f x (y+1) = f x y ∧
    C.coverLabel f (x+1) (y+1) = f x y := by
  classical
  have hz := C.forbidden_forward h
  refine ⟨C.coverLabel_zero f h, ?_, ?_, ?_⟩
  · simp [coverLabel, hz.1, h]
  · by_cases hq : C.L (x-1) (y+1)
    · have hqf : ¬C.L x (y+2) := by
        simpa only [sub_add_cancel, show y+1+1=y+2 by omega]
          using (C.forbidden_forward hq).2.2
      have hm : C.L (x+1) (y+2) := by
        apply (C.rule (x+1) (y+2)).mpr
        simpa only [add_sub_cancel_right, show y+2-1=y+1 by omega]
          using And.intro hqf (And.intro hz.2.2 hz.2.1)
      have heq : f (x-1) (y+1) = f x y := by
        have hs := hf.s_long hq (show C.L ((x-1)+2) ((y+1)+1) by
          simpa only [show x-1+2=x+1 by omega, show y+1+1=y+2 by omega] using hm)
        have ht := hf.t_long h hm
        simp only [show x-1+2=x+1 by omega, show y+1+1=y+2 by omega] at hs
        exact hs.trans ht.symm
      simpa [coverLabel, hz.2.1, hq] using heq
    · simp [coverLabel, hz.2.1, hq, h]
  · simp [coverLabel, hz.2.2, hz.2.1, hz.1]

/-- The first horizontal boundary point has the same label. -/
lemma coverLabel_two_right {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    (hf : C.LabelInvariant f) {x y : ℤ} (h : C.L x y) :
    C.coverLabel f (x+2) y = f x y := by
  classical
  have hz := C.forbidden_forward h
  by_cases hh : C.L (x+2) y
  · exact (C.coverLabel_zero f hh).trans (hf.s_short h hh).symm
  · have hm := (C.snake_right_iff h).mpr hh
    have hs := hf.s_long h hm
    by_cases hq : C.L (x+2) (y-1)
    · have ht := hf.t_short hq (show C.L (x+2) ((y-1)+2) by
        simpa only [show y-1+2=y+1 by omega] using hm)
      have heq : f (x+2) (y-1) = f x y := by
        simp only [show y-1+2=y+1 by omega] at ht
        exact ht.trans hs.symm
      simpa [coverLabel, hh, show x+2-1=x+1 by omega, hz.1, hq] using heq
    · have hq' : C.L (x+1) (y-1) := by
        have hc := C.cover (x+2) y
        simpa only [show x+2-1=x+1 by omega, hh, hz.1, hq,
          false_or] using hc
      have ht := hf.t_long hq' (show C.L ((x+1)+1) ((y-1)+2) by
        simpa only [show x+1+1=x+2 by omega, show y-1+2=y+1 by omega] using hm)
      have heq : f (x+1) (y-1) = f x y := by
        simp only [show x+1+1=x+2 by omega, show y-1+2=y+1 by omega] at ht
        exact ht.trans hs.symm
      simpa [coverLabel, hh, show x+2-1=x+1 by omega, hz.1, hq] using heq

lemma coverLabel_two_right_up {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    (hf : C.LabelInvariant f) {x y : ℤ} (h : C.L x y) :
    C.coverLabel f (x+2) (y+1) = f x y := by
  classical
  by_cases hh : C.L (x+2) y
  · exact (C.coverLabel_tile f hf hh).2.2.1.trans (hf.s_short h hh).symm
  · have hm := (C.snake_right_iff h).mpr hh
    exact (C.coverLabel_zero f hm).trans (hf.s_long h hm).symm

lemma coverLabel_two_up {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    (hf : C.LabelInvariant f) {x y : ℤ} (h : C.L x y) :
    C.coverLabel f x (y+2) = f x y := by
  classical
  have hz := C.forbidden_forward h
  by_cases hh : C.L x (y+2)
  · exact (C.coverLabel_zero f hh).trans (hf.t_short h hh).symm
  · have hm := (C.cosnake_right_iff h).mpr hh
    have ht := hf.t_long h hm
    by_cases hq : C.L (x-1) (y+2)
    · have hs := hf.s_short hq (show C.L ((x-1)+2) (y+2) by
        simpa only [show x-1+2=x+1 by omega] using hm)
      have heq : f (x-1) (y+2) = f x y := by
        simp only [show x-1+2=x+1 by omega] at hs
        exact hs.trans ht.symm
      simpa [coverLabel, hh, hq] using heq
    · have hq' : C.L (x-1) (y+1) := by
        have hc := C.cover x (y+2)
        simpa only [show y+2-1=y+1 by omega, hh, hz.2.1, hq,
          false_or] using hc
      have hs := hf.s_long hq' (show C.L ((x-1)+2) ((y+1)+1) by
        simpa only [show x-1+2=x+1 by omega, show y+1+1=y+2 by omega] using hm)
      have heq : f (x-1) (y+1) = f x y := by
        simp only [show x-1+2=x+1 by omega, show y+1+1=y+2 by omega] at hs
        exact hs.trans ht.symm
      simpa [coverLabel, hh, show y+2-1=y+1 by omega, hz.2.1, hq] using heq

lemma coverLabel_two_up_right {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    (hf : C.LabelInvariant f) {x y : ℤ} (h : C.L x y) :
    C.coverLabel f (x+1) (y+2) = f x y := by
  classical
  by_cases hh : C.L x (y+2)
  · exact (C.coverLabel_tile f hf hh).2.1.trans (hf.t_short h hh).symm
  · have hm := (C.cosnake_right_iff h).mpr hh
    exact (C.coverLabel_zero f hm).trans (hf.t_long h hm).symm

/-- Local covering makes the extended label invariant under both unit shifts. -/
lemma coverLabel_unit_steps {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    (hf : C.LabelInvariant f) (x y : ℤ) :
    C.coverLabel f (x+1) y = C.coverLabel f x y ∧
    C.coverLabel f x (y+1) = C.coverLabel f x y := by
  rcases C.cover x y with h | h | h | h
  · have ht := C.coverLabel_tile f hf h
    exact ⟨ht.2.1.trans ht.1.symm, ht.2.2.1.trans ht.1.symm⟩
  · have ht := C.coverLabel_tile f hf h
    have h0 : C.coverLabel f x y = f (x-1) y := by
      simpa only [sub_add_cancel] using ht.2.1
    have hx : C.coverLabel f (x+1) y = f (x-1) y := by
      simpa only [show x-1+2=x+1 by omega] using C.coverLabel_two_right f hf h
    have hy : C.coverLabel f x (y+1) = f (x-1) y := by
      simpa only [sub_add_cancel] using ht.2.2.2
    exact ⟨hx.trans h0.symm, hy.trans h0.symm⟩
  · have ht := C.coverLabel_tile f hf h
    have h0 : C.coverLabel f x y = f x (y-1) := by
      simpa only [sub_add_cancel] using ht.2.2.1
    have hx : C.coverLabel f (x+1) y = f x (y-1) := by
      simpa only [sub_add_cancel] using ht.2.2.2
    have hy : C.coverLabel f x (y+1) = f x (y-1) := by
      simpa only [show y-1+2=y+1 by omega] using C.coverLabel_two_up f hf h
    exact ⟨hx.trans h0.symm, hy.trans h0.symm⟩
  · have ht := C.coverLabel_tile f hf h
    have h0 : C.coverLabel f x y = f (x-1) (y-1) := by
      simpa only [sub_add_cancel] using ht.2.2.2
    have hx : C.coverLabel f (x+1) y = f (x-1) (y-1) := by
      simpa only [sub_add_cancel, show x-1+2=x+1 by omega]
        using C.coverLabel_two_right_up f hf h
    have hy : C.coverLabel f x (y+1) = f (x-1) (y-1) := by
      simpa only [sub_add_cancel, show y-1+2=y+1 by omega]
        using C.coverLabel_two_up_right f hf h
    exact ⟨hx.trans h0.symm, hy.trans h0.symm⟩

lemma coverLabel_eq_origin {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    (hf : C.LabelInvariant f) (x y : ℤ) :
    C.coverLabel f x y = C.coverLabel f 0 0 := by
  have hx : ∀ x : ℤ, C.coverLabel f x y = C.coverLabel f 0 y := by
    intro x
    induction x using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (C.coverLabel_unit_steps f hf n y).1.trans ih
    | pred n ih =>
      have h := (C.coverLabel_unit_steps f hf (-(n:ℤ)-1) y).1
      have heq : -(n:ℤ)-1+1=-(n:ℤ) := by omega
      rw [heq] at h
      exact h.symm.trans ih
  have hy : ∀ y : ℤ, C.coverLabel f 0 y = C.coverLabel f 0 0 := by
    intro y
    induction y using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (C.coverLabel_unit_steps f hf 0 n).2.trans ih
    | pred n ih =>
      have h := (C.coverLabel_unit_steps f hf 0 (-(n:ℤ)-1)).2
      have heq : -(n:ℤ)-1+1=-(n:ℤ) := by omega
      rw [heq] at h
      exact h.symm.trans ih
  exact (hx x).trans (hy y)

/-- A label invariant along the zero snakes is constant on every zero site.
This is the covering-connectivity theorem, with no periodicity assumption. -/
theorem invariant_label_constant {α : Type*} (C : Config) (f : ℤ → ℤ → α)
    (hf : C.LabelInvariant f) {x y u v : ℤ}
    (hxy : C.L x y) (huv : C.L u v) : f x y = f u v := by
  calc
    f x y = C.coverLabel f x y := (C.coverLabel_zero f hxy).symm
    _ = C.coverLabel f 0 0 := C.coverLabel_eq_origin f hf x y
    _ = C.coverLabel f u v := (C.coverLabel_eq_origin f hf u v).symm
    _ = f u v := C.coverLabel_zero f huv

/-- Any label on the zero subtype invariant under S and T is constant. -/
theorem zero_label_constant {α : Type*} (C : Config) (f : Zero C → α)
    (hs : ∀ z, f (C.S z) = f z) (ht : ∀ z, f (C.T z) = f z)
    (z₀ z : Zero C) : f z₀ = f z := by
  classical
  let raw : ℤ → ℤ → α := fun x y => if h : C.L x y then f ⟨(x,y),h⟩ else f z₀
  have hinv : C.LabelInvariant raw := by
    constructor
    · intro x y h h'
      have heq : C.S ⟨(x,y),h⟩ = ⟨(x+2,y),h'⟩ := by
        apply Subtype.ext
        exact C.S_short ⟨(x,y),h⟩ h'
      have he := hs ⟨(x,y),h⟩
      rw [heq] at he
      simpa only [raw, dif_pos h, dif_pos h'] using he.symm
    · intro x y h h'
      have heq : C.S ⟨(x,y),h⟩ = ⟨(x+2,y+1),h'⟩ := by
        apply Subtype.ext
        exact C.S_long ⟨(x,y),h⟩ ((C.snake_right_iff h).mp h')
      have he := hs ⟨(x,y),h⟩
      rw [heq] at he
      simpa only [raw, dif_pos h, dif_pos h'] using he.symm
    · intro x y h h'
      have heq : C.T ⟨(x,y),h⟩ = ⟨(x,y+2),h'⟩ := by
        apply Subtype.ext
        exact C.T_short ⟨(x,y),h⟩ h'
      have he := ht ⟨(x,y),h⟩
      rw [heq] at he
      simpa only [raw, dif_pos h, dif_pos h'] using he.symm
    · intro x y h h'
      have heq : C.T ⟨(x,y),h⟩ = ⟨(x+1,y+2),h'⟩ := by
        apply Subtype.ext
        exact C.T_long ⟨(x,y),h⟩ ((C.cosnake_right_iff h).mp h')
      have he := ht ⟨(x,y),h⟩
      rw [heq] at he
      simpa only [raw, dif_pos h, dif_pos h'] using he.symm
  have he := C.invariant_label_constant raw hinv z₀.property z.property
  simpa only [raw, dif_pos z₀.property, dif_pos z.property] using he

/-- The commuting integer powers of the two snakes act transitively on all
zeros of the full square lattice. -/
theorem snake_transitive (C : Config) (z₀ z : Zero C) :
    ∃ m n : ℤ, (C.S ^ m) ((C.T ^ n) z₀) = z := by
  classical
  have hc : Commute C.S C.T := by
    apply Equiv.ext
    intro z
    exact C.S_T_apply z
  let orbit : Zero C → Prop := fun z => ∃ m n : ℤ, (C.S^m) ((C.T^n) z₀) = z
  have closedS (q : ℤ) {z : Zero C} (h : orbit z) : orbit ((C.S^q) z) := by
    rcases h with ⟨m,n,h⟩
    refine ⟨q+m,n,?_⟩
    rw [zpow_add, Equiv.Perm.mul_apply, h]
  have closedT (q : ℤ) {z : Zero C} (h : orbit z) : orbit ((C.T^q) z) := by
    rcases h with ⟨m,n,h⟩
    refine ⟨m,q+n,?_⟩
    rw [zpow_add, Equiv.Perm.mul_apply]
    calc
      (C.S^m) ((C.T^q) ((C.T^n) z₀)) = (C.T^q) ((C.S^m) ((C.T^n) z₀)) := by
        exact congrArg (fun p : Equiv.Perm (Zero C) => p ((C.T^n) z₀))
          (hc.zpow_zpow m q).eq
      _ = (C.T^q) z := congrArg (C.T^q) h
  have hs : ∀ z, orbit (C.S z) = orbit z := by
    intro z
    apply propext
    constructor
    · intro h
      have he := closedS (-1) h
      simpa using he
    · intro h
      have he := closedS 1 h
      simpa using he
  have ht : ∀ z, orbit (C.T z) = orbit z := by
    intro z
    apply propext
    constructor
    · intro h
      have he := closedT (-1) h
      simpa using he
    · intro h
      have he := closedT 1 h
      simpa using he
  have hzero : orbit z₀ := by
    refine ⟨0,0,?_⟩
    simp
  exact (C.zero_label_constant orbit hs ht z₀ z).mp hzero

#print axioms invariant_label_constant
#print axioms snake_transitive
end Config
end MiklosPost.Additive
