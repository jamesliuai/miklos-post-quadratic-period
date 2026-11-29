import GeneralSeeded

/-!
Independently authored audit bridge. Its principal theorem does not use
Conjecture4, PublishedConjecture4, paperPlay, or their statement wrappers.
It states recurrence (1) on the original integer heap indices and expands
the positive least eventual-period conclusion explicitly.
-/
namespace IndependentSecondAgent

open MiklosPost

/-- Every integer-index solution of the original recurrence has the claimed
least eventual period. Values at negative heaps are unrestricted. -/
theorem original_recurrence_bound
    (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (w : ℤ → Bool)
    (hw : ∀ n : ℤ, 0 ≤ n →
      w n = !(w (n - a) && w (n - b) && w (n - c))) :
    ∃ p : ℕ, 0 < p ∧ p < c ^ 2 ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → w ((n + p : ℕ) : ℤ) = w (n : ℤ)) ∧
      ∀ q : ℕ, 0 < q →
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n → w ((n + q : ℕ) : ℤ) = w (n : ℤ)) →
        p ≤ q := by
  let A : Moves := ⟨a, b, c, ha, hab, hbc⟩
  let f : ℕ → Bool := fun n => w ((n : ℤ) - c)
  have hf : Valid A f := by
    intro n hn
    change c ≤ n at hn
    have hr := hw ((n : ℤ) - c) (by omega)
    change w ((n : ℤ) - c) =
      !(w (((n - a : ℕ) : ℤ) - c) &&
        w (((n - b : ℕ) : ℤ) - c) &&
        w (((n - c : ℕ) : ℤ) - c))
    simpa only [show (((n - a : ℕ) : ℤ) - c) = ((n : ℤ) - c) - a by omega,
      show (((n - b : ℕ) : ℤ) - c) = ((n : ℤ) - c) - b by omega,
      show (((n - c : ℕ) : ℤ) - c) = ((n : ℤ) - c) - c by omega] using hr
  have heq : f = play A (fun i => f i) := funext (valid_eq_play A f hf)
  obtain ⟨p, hp, hb⟩ := seeded_period_bound A hg (fun i => f i)
  rw [← heq] at hp
  refine ⟨p, hp.1.1, hb, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hp.1.2
    refine ⟨N, ?_⟩
    intro n hn
    have h := hN (n + c) (by omega)
    simpa only [f,
      show (((n + c + p : ℕ) : ℤ) - c) = ((n + p : ℕ) : ℤ) by omega,
      show (((n + c : ℕ) : ℤ) - c) = (n : ℤ) by omega] using h
  · intro q hq htail
    apply hp.2 q
    obtain ⟨N, hN⟩ := htail
    refine ⟨hq, N + c, ?_⟩
    intro n hn
    have h := hN (n - c) (by omega)
    change w (((n + q : ℕ) : ℤ) - c) = w ((n : ℤ) - c)
    simpa only [show (((n - c + q : ℕ) : ℤ)) = (((n + q : ℕ) : ℤ) - c) by omega,
      show (((n - c : ℕ) : ℤ)) = ((n : ℤ) - c) by omega] using h

/-- Concrete integer extension: below -c its values are immaterial. -/
def signedPlay (A : Moves) (S : Fin A.c → Bool) (n : ℤ) : Bool :=
  play A S (n + (A.c : ℤ)).toNat

/-- Seed coordinate i represents heap i-c, including both endpoints. -/
theorem signedPlay_seed (A : Moves) (S : Fin A.c → Bool) (i : Fin A.c) :
    signedPlay A S ((i.val : ℤ) - A.c) = S i := by
  simpa only [signedPlay, sub_add_cancel, Int.toNat_natCast] using play_seed A S i

/-- The same seed realizes recurrence (1), with no restriction on S. -/
theorem signedPlay_recurrence (A : Moves) (S : Fin A.c → Bool) (n : ℤ)
    (hn : 0 ≤ n) :
    signedPlay A S n =
      !(signedPlay A S (n - A.a) && signedPlay A S (n - A.b) &&
        signedPlay A S (n - A.c)) := by
  have ha := A.positive
  have hab := A.ab
  have hbc := A.bc
  have hk : A.c ≤ (n + (A.c : ℤ)).toNat := by omega
  have hr := play_valid A S (n + (A.c : ℤ)).toNat hk
  simpa only [signedPlay, nand3,
    show (n - (A.a : ℤ) + A.c).toNat = (n + (A.c : ℤ)).toNat - A.a by omega,
    show (n - (A.b : ℤ) + A.c).toNat = (n + (A.c : ℤ)).toNat - A.b by omega,
    show (n - (A.c : ℤ) + A.c).toNat = (n + (A.c : ℤ)).toNat - A.c by omega] using hr

/-- Independent explicit all-seeds conclusion at nonnegative heaps. -/
theorem all_seeds_bound (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) (S : Fin c → Bool) :
    let A : Moves := ⟨a, b, c, ha, hab, hbc⟩
    ∃ p : ℕ, 0 < p ∧ p < c ^ 2 ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        signedPlay A S (n + p) = signedPlay A S n) ∧
      ∀ q : ℕ, 0 < q →
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          signedPlay A S (n + q) = signedPlay A S n) → p ≤ q := by
  let A : Moves := ⟨a, b, c, ha, hab, hbc⟩
  simpa only [Nat.cast_add] using
    original_recurrence_bound a b c ha hab hbc hg (signedPlay A S)
      (signedPlay_recurrence A S)

#print axioms original_recurrence_bound
#print axioms signedPlay_seed
#print axioms signedPlay_recurrence
#print axioms all_seeds_bound
#print axioms MiklosPost.conjecture4_proved
#print axioms MiklosPost.published_conjecture4_proved

end IndependentSecondAgent
