module

public import GeneralLocal
public import GeneralFinite

@[expose] public section

namespace MiklosPost.GeneralConnected

variable {G : Type*} [AddCommGroup G] [Finite G]

namespace Config

/-- An arbitrary label on losing points, extended harmlessly off that set. -/
noncomputable def zeroLabel {α : Type*} (C : Config G) (f : C.Zero → α)
    (x₀ : C.Zero) (x : G) : α := by
  classical
  exact if h : C.L x then f ⟨x,h⟩ else f x₀

lemma zeroLabel_at {α : Type*} (C : Config G) (f : C.Zero → α)
    (x₀ x : C.Zero) : C.zeroLabel f x₀ x.1 = f x := by
  classical
  simp [zeroLabel,x.2]

lemma zeroLabel_ab0 {α : Type*} (C : Config G) (f : C.Zero → α)
    (x₀ : C.Zero) (hf : ∀ x, f (C.U x)=f x)
    {x : G} (hx : C.L x) (hy : C.L (x+C.a+C.b)) :
    C.zeroLabel f x₀ x=C.zeroLabel f x₀ (x+C.a+C.b) := by
  let X : C.Zero := ⟨x,hx⟩
  let Y : C.Zero := ⟨x+C.a+C.b,hy⟩
  have he : C.U X=Y := by
    apply Subtype.ext
    exact C.U_forward X ((C.u_iff X).mpr hy)
  have hh := hf X
  rw [he] at hh
  simpa only [← C.zeroLabel_at f x₀ X, ← C.zeroLabel_at f x₀ Y] using hh.symm

lemma zeroLabel_ab1 {α : Type*} (C : Config G) (f : C.Zero → α)
    (x₀ : C.Zero) (hf : ∀ x, f (C.U x)=f x)
    {x : G} (hx : C.L x) (hy : C.L (x+C.a+C.b-C.c)) :
    C.zeroLabel f x₀ x=C.zeroLabel f x₀ (x+C.a+C.b-C.c) := by
  let X : C.Zero := ⟨x,hx⟩
  let Y : C.Zero := ⟨x+C.a+C.b-C.c,hy⟩
  have hu : C.u X=false := by
    have hn : ¬C.u X=true := by
      intro hh
      exact (C.pair_ab hx).mp ((C.u_iff X).mp hh) hy
    cases h : C.u X <;> simp_all
  have he : C.U X=Y := by
    apply Subtype.ext
    exact C.U_back X hu
  have hh := hf X
  rw [he] at hh
  simpa only [← C.zeroLabel_at f x₀ X, ← C.zeroLabel_at f x₀ Y] using hh.symm

/-- Joint transitivity in the form most useful for finite dynamical arguments:
every label invariant under all three snakes is constant. -/
theorem snake_label_constant {α : Type*} (C : Config G)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c)
    (f : C.Zero → α)
    (hU : ∀ x, f (C.U x)=f x)
    (hV : ∀ x, f (C.V x)=f x)
    (hW : ∀ x, f (C.W x)=f x) (x y : C.Zero) : f x=f y := by
  let F := C.zeroLabel f x
  have hf : C.LabelInvariant F := by
    constructor
    · exact C.zeroLabel_ab0 f x hU
    · exact C.zeroLabel_ab1 f x hU
    · exact C.swapBC.zeroLabel_ab0 f x hV
    · exact C.swapBC.zeroLabel_ab1 f x hV
    · exact C.rotate.zeroLabel_ab0 f x hW
    · exact C.rotate.zeroLabel_ab1 f x hW
  have hh := C.invariant_label_constant F hf hgen x.2 y.2
  simpa only [F,C.zeroLabel_at] using hh

#print axioms snake_label_constant

/-- A nonempty collection of wholly forward W-orbits fills the losing set,
provided the local square rules make it invariant under the other snakes. -/
theorem uniform_global (C : Config G)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c)
    (hUprop : ∀ x, C.u x=true → C.w x=true → C.u (C.W x)=true)
    (hVprop : ∀ x, C.v x=true → C.w x=true → C.v (C.W x)=true)
    (hUsquare : ∀ x, C.w x=true → C.u (C.W x)=C.u x →
      C.w (C.U x)=true ∧ C.U (C.W x)=C.W (C.U x))
    (hVsquare : ∀ x, C.w x=true → C.v (C.W x)=C.v x →
      C.w (C.V x)=true ∧ C.V (C.W x)=C.W (C.V x))
    (x₀ : C.Zero) (hx₀ : GeneralFinite.UniformOrbit C.W C.w x₀) :
    ∀ x : C.Zero, C.w x=true := by
  let H := GeneralFinite.UniformOrbit C.W C.w
  have hU : ∀ x, H x → H (C.U x) := fun x hx =>
    GeneralFinite.uniform_invariant C.U C.W C.u C.w hUprop hUsquare hx
  have hV : ∀ x, H x → H (C.V x) := fun x hx =>
    GeneralFinite.uniform_invariant C.V C.W C.v C.w hVprop hVsquare hx
  have hW : ∀ x, H x → H (C.W x) := fun x hx =>
    GeneralFinite.uniform_step C.W C.w hx
  have hconst := C.snake_label_constant hgen H
    (fun x => propext (GeneralFinite.stable_iff C.U H hU x))
    (fun x => propext (GeneralFinite.stable_iff C.V H hV x))
    (fun x => propext (GeneralFinite.stable_iff C.W H hW x))
  intro x
  apply GeneralFinite.uniform_zero C.W C.w
  change H x
  rw [← hconst x₀ x]
  exact hx₀

/-- If the third snake is forward everywhere, its pair sum is a period of
the entire losing predicate, including winning points. -/
theorem all_w_period (C : Config G) (hw : ∀ x : C.Zero, C.w x=true) :
    ∀ x : G, C.L (x+(C.b+C.c)) ↔ C.L x := by
  have hf : ∀ x : G, C.L x → C.L (x+(C.b+C.c)) := by
    intro x hx
    have hh := (C.W (⟨x,hx⟩ : C.Zero)).2
    rw [C.W_forward _ (hw _)] at hh
    simpa only [add_assoc] using hh
  exact GeneralFinite.stable_iff (Equiv.addRight (C.b+C.c)) C.L hf

#print axioms uniform_global
#print axioms all_w_period

lemma generation_swapBC (C : Config G)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c) :
    ∀ q : G, ∃ r s t : ℤ,
      q=r • C.swapBC.a+s • C.swapBC.b+t • C.swapBC.c := by
  intro q
  obtain ⟨r,s,t,h⟩ := hgen q
  refine ⟨r,t,s,?_⟩
  dsimp [swapBC]
  rw [h]
  abel

lemma generation_swapAB (C : Config G)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c) :
    ∀ q : G, ∃ r s t : ℤ,
      q=r • C.swapAB.a+s • C.swapAB.b+t • C.swapAB.c := by
  intro q
  obtain ⟨r,s,t,h⟩ := hgen q
  refine ⟨s,r,t,?_⟩
  dsimp [swapAB]
  rw [h]
  abel

lemma generation_rotate (C : Config G)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c) :
    ∀ q : G, ∃ r s t : ℤ,
      q=r • C.rotate.a+s • C.rotate.b+t • C.rotate.c := by
  intro q
  obtain ⟨r,s,t,h⟩ := hgen q
  refine ⟨s,t,r,?_⟩
  dsimp [rotate]
  rw [h]
  abel

/-- The crucial short-period alternative: a bad mixed square forces the
omitted pair sum to be a period of the whole word. -/
theorem badUV_period (C : Config G)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c)
    {x : C.Zero} (hbad : C.BadUV x) :
    ∀ z : G, C.L (z+(C.b+C.c)) ↔ C.L z := by
  apply C.all_w_period
  exact C.uniform_global hgen
    (fun x hu hw => (C.uw_tt x hu hw).1)
    (fun x hv hw => (C.vw_tt x hv hw).1)
    C.uw_square C.vw_square x (C.badUV_uniform hbad)

/-- If the pair sum is not a period, every square preserves both flags. -/
theorem uv_flags_of_not_period (C : Config G)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c)
    (hnper : ¬∀ z : G, C.L (z+(C.b+C.c)) ↔ C.L z) (x : C.Zero) :
    C.u (C.V x)=C.u x ∧ C.v (C.U x)=C.v x := by
  have hn : ¬C.BadUV x := fun h => hnper (C.badUV_period hgen h)
  have hn' : ¬C.swapBC.BadUV x := by
    intro h
    apply hnper
    have hh := C.swapBC.badUV_period (C.generation_swapBC hgen) h
    simpa only [swapBC,add_comm] using hh
  have hb := C.uv_balance x
  simp only [BadUV,swapBC_u,swapBC_v,swapBC_U,swapBC_V] at hn hn'
  cases h₁ : C.u x <;> cases h₂ : C.v x <;>
    cases h₃ : C.u (C.V x) <;> cases h₄ : C.v (C.U x) <;>
    simp_all [GeneralFinite.bit]

#print axioms badUV_period
#print axioms uv_flags_of_not_period

/-- In a primitive configuration whose three pair sums are nonzero, all
six cross-flag invariances hold. Long original cycles meet these hypotheses. -/
theorem all_flags_of_primitive (C : Config G)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c)
    (hper : ∀ δ : G, (∀ z, C.L (z+δ) ↔ C.L z) → δ=0)
    (hab : C.a+C.b≠0) (hac : C.a+C.c≠0) (hbc : C.b+C.c≠0) :
    (∀ x, C.u (C.V x)=C.u x) ∧ (∀ x, C.u (C.W x)=C.u x) ∧
    (∀ x, C.v (C.U x)=C.v x) ∧ (∀ x, C.v (C.W x)=C.v x) ∧
    (∀ x, C.w (C.U x)=C.w x) ∧ (∀ x, C.w (C.V x)=C.w x) := by
  have huv := C.uv_flags_of_not_period hgen (fun h => hbc (hper _ h))
  have huw : ∀ x, C.u (C.W x)=C.u x ∧ C.w (C.U x)=C.w x := by
    have hh := C.swapAB.uv_flags_of_not_period (C.generation_swapAB hgen)
      (fun h => hac (hper _ h))
    simpa only [swapAB_u,swapAB_v,swapAB_U,swapAB_V] using hh
  have hvw : ∀ x, C.v (C.W x)=C.v x ∧ C.w (C.V x)=C.w x := by
    have hh := C.rotate.rotate.uv_flags_of_not_period
      (C.rotate.generation_rotate (C.generation_rotate hgen))
      (fun h => hab (hper _ h))
    simpa only [rotate_rotate_u,rotate_rotate_v,rotate_rotate_U,rotate_rotate_V] using hh
  exact ⟨fun x => (huv x).1,fun x => (huw x).1,fun x => (huv x).2,
    fun x => (hvw x).1,fun x => (huw x).2,fun x => (hvw x).2⟩

#print axioms all_flags_of_primitive

end Config
end MiklosPost.GeneralConnected
