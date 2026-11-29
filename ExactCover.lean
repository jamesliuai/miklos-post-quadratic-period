module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace MiklosPost.ExactCover

/-- Three unit complex numbers summing with 1 to zero contain -1.
    This is the algebraic core of the exact-cover spectral argument. -/
theorem unit_sum_four_antipodal (x y z : ℂ)
    (hx : x * star x = 1) (hy : y * star y = 1) (hz : z * star z = 1)
    (hs : 1 + x + y + z = 0) : x = -1 ∨ y = -1 ∨ z = -1 := by
  have hc : 1 + star x + star y + star z = 0 := by
    simpa only [star_add, star_one, star_zero] using congrArg star hs
  have hm : x*y*z + y*z + x*z + x*y = 0 := by
    calc
      x*y*z + y*z + x*z + x*y = x*y*z*(1 + star x + star y + star z) := by
        calc
          x*y*z + y*z + x*z + x*y =
              x*y*z + (x*star x)*(y*z) + (y*star y)*(x*z) + (z*star z)*(x*y) := by
                rw [hx, hy, hz]; ring
          _ = x*y*z*(1 + star x + star y + star z) := by ring
      _ = 0 := by rw [hc]; ring
  have hf : (1+x)*(1+y)*(1+z) = 0 := by
    linear_combination hs + hm
  rcases mul_eq_zero.mp hf with hxy | hz'
  · rcases mul_eq_zero.mp hxy with hx' | hy'
    · left; linear_combination hx'
    · right; left; linear_combination hy'
  · right; right; linear_combination hz'

/-- The numerical strict inequality for the additive exact-cover case. -/
theorem four_mul_lt_square_sum (a b : ℕ) (hab : a < b) :
    4 * a * b < (a+b)^2 := by nlinarith [sq_nonneg ((b : ℤ) - a)]

/-- The numerical inequality used for the nonadditive exact-cover case. -/
theorem twice_product_lt_square (x y c : ℕ) (h : x+y < c) :
    2*x*y < c^2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]

#print axioms unit_sum_four_antipodal
#print axioms four_mul_lt_square_sum
#print axioms twice_product_lt_square
end MiklosPost.ExactCover
