module

public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

/-!
# Miklós–Post quadratic period conjecture

Conjecture 4 of Miklós and Post, arXiv:2312.02426v1, asks for a strict
quadratic bound for every seed of a three-move subtraction recurrence with
joint gcd one. Here `true` represents a winning position (1) and `false`
a losing position (0). The recurrence is equation (1) of that paper.

`quadratic_period` asserts that every integer-indexed recurrence sequence has
a least positive eventual period strictly less than `c^2`. Its negative-heap
values are unrestricted. `every_seed_realized` supplies such a sequence for
every seed on heaps `-c, ..., -1`, so the first assertion applies to all seeds.
Neither pairwise coprimality nor `c = a + b` is assumed.

The proof is developed in this repository, with substantial OpenAI Codex
assistance; the cited paper supplies the conjecture, not a proof. The intended
research audience includes combinatorial game theorists studying subtraction
games and periodic winning sequences. See the README and formalization.yaml
for the argument, provenance, and review limits. The two deliberate `sorry`
terms below are specification holes; Comparator checks the proved Solution.
-/
namespace MiklosPostOriginal

/-- The unrestricted strict bound, including positivity and leastness. -/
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

/-- Every binary seed has an integer-indexed realization of recurrence (1). -/
theorem every_seed_realized
    (a b c : Nat) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (S : Fin c → Bool) :
    ∃ w : Int → Bool,
      (∀ i : Fin c, w ((i.val:Int)-c) = S i) ∧
      (∀ n : Int, 0 ≤ n →
        (w n = false ↔ w (n-a) = true ∧ w (n-b) = true ∧ w (n-c) = true)) := by
  sorry

end MiklosPostOriginal
