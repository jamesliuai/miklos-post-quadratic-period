module

public import Mathlib.Tactic

@[expose] public section

/-!
Reusable algebraic steps for the additive subclass proof.
The hypotheses below are explicit; this file by itself does not prove that
all subtraction-game lifts satisfy the geometric hypotheses.
-/
namespace MiklosPost.AdditiveAlgebra

/-- A map commuting with a transitive abelian action is one action element
on the entire space, once it is identified at one base point. -/
theorem commuting_map_eq_action {G X : Type*} [AddCommGroup G]
    (act : G → X → X)
    (hadd : ∀ g h x, act (g+h) x = act g (act h x))
    (x₀ : X) (htrans : ∀ x, ∃ g, act g x₀ = x)
    (τ : X → X) (hcomm : ∀ g x, τ (act g x) = act g (τ x))
    (h : G) (hbase : τ x₀ = act h x₀) :
    ∀ x, τ x = act h x := by
  intro x
  obtain ⟨g, rfl⟩ := htrans x
  rw [hcomm, hbase, ← hadd, add_comm g h, hadd]

/-- Transitivity supplies the action element used in the previous lemma. -/
theorem commuting_map_is_action {G X : Type*} [AddCommGroup G]
    (act : G → X → X)
    (hadd : ∀ g h x, act (g+h) x = act g (act h x))
    (x₀ : X) (htrans : ∀ x, ∃ g, act g x₀ = x)
    (τ : X → X) (hcomm : ∀ g x, τ (act g x) = act g (τ x)) :
    ∃ h, ∀ x, τ x = act h x := by
  obtain ⟨h, hh⟩ := htrans (τ x₀)
  exact ⟨h, commuting_map_eq_action act hadd x₀ htrans τ hcomm h hh.symm⟩

/-- The deck identity forces the two snake displacements to be constant.
Here `S` and `T` denote the positive iterates already selected by the deck
relation, rather than the one-step snakes. -/
theorem deck_forces_fixed_displacements {X : Type*}
    (x y : X → ℤ) (S T τ : X → X) (a b β α : ℤ)
    (hSx : ∀ z, x (S z) = x z + 2*β)
    (hTy : ∀ z, y (T z) = y z + 2*α)
    (hτx : ∀ z, x (τ z) = x z + b)
    (hτy : ∀ z, y (τ z) = y z - a)
    (hrel : ∀ z, S z = τ (T z)) :
    (∀ z, y (S z) = y z + (2*α-a)) ∧
    (∀ z, x (T z) = x z + (2*β-b)) := by
  constructor
  · intro z
    rw [hrel, hτy, hTy]
    ring
  · intro z
    have hz := hSx z
    rw [hrel, hτx] at hz
    omega

/-- The displacement cone excludes a relation with the opposite signs:
S to a negative power and T to a positive power cannot translate by (b,-a). -/
theorem reverse_deck_sign_impossible (a b m n d k : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (hd : d ≤ m) (hk : k ≤ n)
    (hx : b + 2*m = k) (hy : -a + d = 2*n) : False := by
  omega

/-- The exact integer identity obtained from the two deck coordinates. -/
theorem deck_count_identity (a b e d k l β α : ℤ)
    (hβ : β = e+d) (hα : α = k+l)
    (hx : 2*β-k = b) (hy : d-2*α = -a) :
    2*e + 3*k + 4*l = b + 2*a := by
  omega

/-- The projected translation can be expressed in snake counts. -/
theorem projected_translation_identity (a b e d k l β α : ℤ)
    (hβ : β = e+d) (hα : α = k+l)
    (hx : 2*β-k = b) (hy : d-2*α = -a) :
    2*a*β + b*d = (a+2*b)*k + 2*b*l := by
  calc
    2*a*β + b*d = a*k + 2*b*α := by
      linear_combination a * hx + b * hy
    _ = (a+2*b)*k + 2*b*l := by rw [hα]; ring

/-- Conditional numerical conclusion of the additive proof: the actual
projected translation is positive and strictly below (a+b)^2. -/
theorem additive_numeric_bound (a b e d k l β α : ℤ)
    (ha : 0 < a) (hb : 0 < b)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hβ : β = e+d) (hα : α = k+l)
    (hx : 2*β-k = b) (hy : d-2*α = -a) :
    let σ := 2*a*β + b*d
    0 < σ ∧ 3*σ ≤ (a+2*b)*(2*a+b) ∧
      4*((a+2*b)*(2*a+b)) ≤ 9*(a+b)^2 ∧ σ < (a+b)^2 := by
  dsimp only
  have hβpos : 0 < β := by omega
  have hpos : 0 < 2*a*β + b*d := by
    nlinarith [mul_pos ha hβpos, mul_nonneg (le_of_lt hb) hd]
  have hcount := deck_count_identity a b e d k l β α hβ hα hx hy
  have hσ := projected_translation_identity a b e d k l β α hβ hα hx hy
  have hmult := congrArg (fun t : ℤ => (a+2*b)*t) hcount
  have hlin : 3*(2*a*β+b*d) ≤ (a+2*b)*(2*a+b) := by
    have h₁ : 0 ≤ (a+2*b)*e := mul_nonneg (by omega) he
    have h₂ : 0 ≤ (4*a+2*b)*l := mul_nonneg (by omega) hl
    nlinarith [hσ, hmult]
  have hquad : 4*((a+2*b)*(2*a+b)) ≤ 9*(a+b)^2 := by
    nlinarith [sq_nonneg (a-b)]
  refine ⟨hpos, hlin, hquad, ?_⟩
  nlinarith [sq_pos_of_pos (show 0 < a+b by omega)]

/-- A period of the complete lifted losing set projects to a period of the
binary word, provided every integer is attained by the projection. The
surjectivity hypothesis is where the coprimality argument is used. -/
theorem zero_translation_projects_to_period
    (w : ℤ → Bool) (a b h₁ h₂ : ℤ)
    (hsurj : ∀ n : ℤ, ∃ x y : ℤ, a*x+b*y = n)
    (hzero : ∀ x y : ℤ,
      w (a*x+b*y) = false ↔ w (a*(x+h₁)+b*(y+h₂)) = false) :
    Function.Periodic w (a*h₁+b*h₂) := by
  intro n
  obtain ⟨x,y,hxy⟩ := hsurj n
  have h := hzero x y
  have he : a*(x+h₁)+b*(y+h₂) = n + (a*h₁+b*h₂) := by
    linear_combination hxy
  rw [hxy, he] at h
  cases hw₁ : w n <;> cases hw₂ : w (n+(a*h₁+b*h₂)) <;> simp_all

#print axioms commuting_map_eq_action
#print axioms commuting_map_is_action
#print axioms deck_forces_fixed_displacements
#print axioms reverse_deck_sign_impossible
#print axioms deck_count_identity
#print axioms projected_translation_identity
#print axioms additive_numeric_bound
#print axioms zero_translation_projects_to_period
end MiklosPost.AdditiveAlgebra
