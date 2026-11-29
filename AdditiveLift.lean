module

public import QuadraticPeriod
public import AdditiveLocal
public import AdditivePeriod
public import Mathlib.Data.Int.GCD

@[expose] public section

namespace MiklosPost.Additive

lemma nand3_false_iff (x y z : Bool) :
    nand3 x y z = false ↔ x ≠ false ∧ y ≠ false ∧ z ≠ false := by
  cases x <;> cases y <;> cases z <;> decide

/-- The original integer recurrence lifted to the square lattice. -/
def liftConfig (w : ℤ → Bool) (a b : ℤ)
    (hr : ∀ n, w n = nand3 (w (n-a)) (w (n-b)) (w (n-(a+b)))) : Config where
  L x y := w (a*x+b*y) = false
  rule x y := by
    have h₁ : a*(x-1)+b*y = a*x+b*y-a := by ring
    have h₂ : a*x+b*(y-1) = a*x+b*y-b := by ring
    have h₃ : a*(x-1)+b*(y-1) = a*x+b*y-(a+b) := by ring
    change w (a*x+b*y) = false ↔
      w (a*(x-1)+b*y) ≠ false ∧ w (a*x+b*(y-1)) ≠ false ∧
      w (a*(x-1)+b*(y-1)) ≠ false
    rw [h₁,h₂,h₃,hr (a*x+b*y),nand3_false_iff]

@[simp] lemma liftConfig_L (w : ℤ → Bool) (a b : ℤ) (hr) (x y : ℤ) :
    (liftConfig w a b hr).L x y ↔ w (a*x+b*y) = false := Iff.rfl

lemma liftConfig_deck (w : ℤ → Bool) (a b : ℤ) (hr) (x y : ℤ) :
    (liftConfig w a b hr).L (x+b) (y-a) ↔ (liftConfig w a b hr).L x y := by
  simp only [liftConfig_L]
  rw [show a*(x+b)+b*(y-a) = a*x+b*y by ring]

/-- Whole-set coprimality for an additive triple is exactly gcd(a,b)=1. -/
lemma additive_gcd_iff (a b : ℕ) :
    Nat.gcd (Nat.gcd a b) (a+b) = 1 ↔ Nat.gcd a b = 1 := by
  have hd : Nat.gcd a b ∣ a+b := dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  rw [Nat.gcd_eq_left hd]

/-- The integer projection of the lattice is onto, by Bézout. -/
lemma nat_coprime_projection_surjective (a b : ℕ) (hg : Nat.gcd a b = 1) :
    ∀ n : ℤ, ∃ x y : ℤ, (a:ℤ)*x+(b:ℤ)*y=n := by
  intro n
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hg] at h
  refine ⟨n * Nat.gcdA a b, n * Nat.gcdB a b, ?_⟩
  linear_combination -n*h



#print axioms liftConfig

/-- The complete additive-subclass bound for a bi-infinite winning sequence.
The period supplied need not be the least one; hence the least period is
bounded by the same inequalities. -/
theorem integer_additive_period (w : ℤ → Bool) (a b : ℕ)
    (ha : 0<a) (hb : 0<b) (hg : Nat.gcd a b = 1)
    (hr : ∀ n, w n = nand3 (w (n-(a:ℤ))) (w (n-(b:ℤ)))
      (w (n-((a:ℤ)+(b:ℤ))))) :
    ∃ σ : ℕ, 0<σ ∧ Function.Periodic w (σ:ℤ) ∧
      3*σ ≤ (a+2*b)*(2*a+b) ∧ 4*σ ≤ 3*(a+b)^2 ∧ σ < (a+b)^2 := by
  let C := liftConfig w (a:ℤ) (b:ℤ) hr
  have haz : (0:ℤ)<a := by exact_mod_cast ha
  have hbz : (0:ℤ)<b := by exact_mod_cast hb
  obtain ⟨u,v,hzero,hpos,h₃,h₄,hlt⟩ :=
    C.exists_bounded_translation a b haz hbz (liftConfig_deck w a b hr)
  let σ := ((a:ℤ)*u+(b:ℤ)*v).toNat
  have hσ : (σ:ℤ) = (a:ℤ)*u+(b:ℤ)*v := Int.toNat_of_nonneg (le_of_lt hpos)
  have hper : Function.Periodic w ((a:ℤ)*u+(b:ℤ)*v) := by
    apply MiklosPost.AdditiveAlgebra.zero_translation_projects_to_period w a b u v
      (nat_coprime_projection_surjective a b hg)
    intro x y
    exact (hzero x y).symm
  refine ⟨σ, by omega, ?_, ?_, ?_, ?_⟩
  · simpa only [hσ] using hper
  · have hh : (3:ℤ)*(σ:ℤ) ≤ ((a:ℤ)+2*(b:ℤ))*(2*(a:ℤ)+(b:ℤ)) := by
      simpa only [hσ] using h₃
    exact_mod_cast hh
  · have hh : (4:ℤ)*(σ:ℤ) ≤ 3*((a:ℤ)+(b:ℤ))^2 := by
      simpa only [hσ] using h₄
    exact_mod_cast hh
  · have hh : (σ:ℤ) < ((a:ℤ)+(b:ℤ))^2 := by simpa only [hσ] using hlt
    exact_mod_cast hh

#print axioms integer_additive_period
#print axioms liftConfig_deck
#print axioms additive_gcd_iff
#print axioms nat_coprime_projection_surjective
end MiklosPost.Additive
