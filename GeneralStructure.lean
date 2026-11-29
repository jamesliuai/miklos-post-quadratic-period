module

public import GeneralCommutation
public import GeneralSnakeProduct

@[expose] public section

namespace MiklosPost.GeneralConnected
namespace Config

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The six cross-flag invariances supplied by the long-period commutation argument. -/
structure CrossFlags (C : Config G) : Prop where
  uV : ∀ x, C.u (C.V x)=C.u x
  uW : ∀ x, C.u (C.W x)=C.u x
  vU : ∀ x, C.v (C.U x)=C.v x
  vW : ∀ x, C.v (C.W x)=C.v x
  wU : ∀ x, C.w (C.U x)=C.w x
  wV : ∀ x, C.w (C.V x)=C.w x

noncomputable def stepU (C : Config G) (x : C.Zero) : G :=
  if C.u x=true then C.a+C.b else C.a+C.b-C.c
noncomputable def stepV (C : Config G) (x : C.Zero) : G :=
  if C.v x=true then C.a+C.c else C.a+C.c-C.b
noncomputable def stepW (C : Config G) (x : C.Zero) : G :=
  if C.w x=true then C.b+C.c else C.b+C.c-C.a

lemma U_step_eq (C : Config G) (x : C.Zero) :
    (C.U x).val=x.val+C.stepU x := by
  cases h : C.u x
  · simpa [stepU,h,add_assoc,add_sub_assoc] using C.U_back x h
  · simpa [stepU,h,add_assoc,add_sub_assoc] using C.U_forward x h
lemma V_step_eq (C : Config G) (x : C.Zero) :
    (C.V x).val=x.val+C.stepV x := by
  cases h : C.v x
  · simpa [stepV,h,add_assoc,add_sub_assoc] using C.V_back x h
  · simpa [stepV,h,add_assoc,add_sub_assoc] using C.V_forward x h
lemma W_step_eq (C : Config G) (x : C.Zero) :
    (C.W x).val=x.val+C.stepW x := by
  cases h : C.w x
  · simpa [stepW,h,add_assoc,add_sub_assoc] using C.W_back x h
  · simpa [stepW,h,add_assoc,add_sub_assoc] using C.W_forward x h

lemma crossFlags_commute_UV (C : Config G) (hf : C.CrossFlags) : Commute C.U C.V := by
  apply Equiv.ext
  intro x
  exact C.uv_commute_of_flags x (hf.uV x) (hf.vU x)
lemma crossFlags_commute_UW (C : Config G) (hf : C.CrossFlags) : Commute C.U C.W := by
  apply Equiv.ext
  intro x
  simpa only [Equiv.Perm.mul_apply,swapAB_U,swapAB_V,swapAB_u,swapAB_v] using
    C.swapAB.uv_commute_of_flags x (by simpa using hf.uW x) (by simpa using hf.wU x)
lemma crossFlags_commute_VW (C : Config G) (hf : C.CrossFlags) : Commute C.V C.W := by
  apply Equiv.ext
  intro x
  simpa only [Equiv.Perm.mul_apply,rotate_rotate_U,rotate_rotate_V,rotate_rotate_u,rotate_rotate_v] using
    C.rotate.rotate.uv_commute_of_flags x (by simpa using hf.vW x) (by simpa using hf.wV x)

/-- The geometric connectivity theorem and cross flags yield the actual
three-integer-power orbit transitivity used in the finite product theorem. -/
theorem crossFlags_transitive (C : Config G) (hf : C.CrossFlags)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c) :
    ∀ x y : C.Zero, ∃ m n k : ℤ, (C.U^m) ((C.V^n) ((C.W^k) x))=y := by
  apply MiklosPost.GeneralSnakeProduct.triple_transitive_of_invariant_labels C.U C.V C.W
    (C.crossFlags_commute_UV hf) (C.crossFlags_commute_UW hf) (C.crossFlags_commute_VW hf)
  intro f hU hV hW x y
  exact C.snake_label_constant hgen f hU hV hW x y

/-- The three snake orders multiply to the exact number of losing residues.
All ingredients are proved except the explicit inputs: cross flags,
generation by the original moves, and primitive translation rigidity. -/
theorem snake_card_product (C : Config G) [Fintype C.Zero]
    (hf : C.CrossFlags)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c)
    (hrigid : ∀ (P : Equiv.Perm C.Zero) (δ : G),
      (∀ x, (P x).val=x.val+δ) → P=1) (x₀ : C.Zero) :
    Fintype.card C.Zero = orderOf C.U * orderOf C.V * orderOf C.W := by
  apply MiklosPost.GeneralSnakeProduct.card_eq_product_orders Subtype.val C.U C.V C.W
    C.stepU C.stepV C.stepW C.U_step_eq C.V_step_eq C.W_step_eq
    (C.crossFlags_commute_UV hf) (C.crossFlags_commute_UW hf) (C.crossFlags_commute_VW hf)
  · intro x; simp only [stepU,hf.uV x]
  · intro x; simp only [stepU,hf.uW x]
  · intro x; simp only [stepV,hf.vU x]
  · intro x; simp only [stepV,hf.vW x]
  · intro x; simp only [stepW,hf.wU x]
  · intro x; simp only [stepW,hf.wV x]
  · exact C.crossFlags_transitive hf hgen
  · exact hrigid
  · exact x₀

#print axioms crossFlags_transitive
#print axioms snake_card_product
end Config
end MiklosPost.GeneralConnected
