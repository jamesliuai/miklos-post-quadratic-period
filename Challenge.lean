import Mathlib.Data.Nat.GCD.Basic

/- Trusted challenge: only standard-library mathematical definitions.
   The two sorry terms mark Comparator challenge holes, not accepted proofs. -/
namespace MiklosPostOriginal

theorem quadratic_period
    (a b c : Nat) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (w : Int → Bool)
    (rule : ∀ n : Int, 0 ≤ n →
      (w n = false ↔ w (n-a) = true ∧ w (n-b) = true ∧ w (n-c) = true)) :
    ∃ p : Nat, 0 < p ∧ p < c^2 ∧
      (∃ N : Nat, ∀ n : Nat, N ≤ n → w ((n:Int)+p) = w n) ∧
      (∀ q : Nat, 0 < q →
        (∃ N : Nat, ∀ n : Nat, N ≤ n → w ((n:Int)+q) = w n) → p ≤ q) := by
  sorry

theorem every_seed_realized
    (a b c : Nat) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (S : Fin c → Bool) :
    ∃ w : Int → Bool,
      (∀ i : Fin c, w ((i.val:Int)-c) = S i) ∧
      (∀ n : Int, 0 ≤ n →
        (w n = false ↔ w (n-a) = true ∧ w (n-b) = true ∧ w (n-c) = true)) := by
  sorry

end MiklosPostOriginal
