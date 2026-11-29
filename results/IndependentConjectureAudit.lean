import GeneralSeeded

open MiklosPost

/-- Independent audit: expand the period and leastness predicates, retain
arbitrary positive ordered natural moves and all c-bit seeds, and use the
paper's original n>=0 indices rather than the seed-prefixed indices. -/
example (a b c : ℕ) (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hg : Nat.gcd (Nat.gcd a b) c=1) (S : Fin c → Bool) :
    let A : Moves := ⟨a,b,c,ha,hab,hbc⟩
    let w : ℕ → Bool := fun n => play A S (n+c)
    ∃ p : ℕ, 0<p ∧
      (∃ N : ℕ, ∀ n : ℕ, N≤n → w (n+p)=w n) ∧
      (∀ q : ℕ, 0<q → (∃ N : ℕ, ∀ n : ℕ, N≤n → w (n+q)=w n) → p≤q) ∧
      p<c^2 := by
  let A : Moves := ⟨a,b,c,ha,hab,hbc⟩
  obtain ⟨p,hp,hb⟩ := published_conjecture4_proved A hg S
  exact ⟨p,hp.1.1,hp.1.2,fun q hq htail => hp.2 q ⟨hq,htail⟩,hb⟩

example : MiklosPost.Conjecture4 := MiklosPost.conjecture4_proved
example : MiklosPost.PublishedConjecture4 := MiklosPost.published_conjecture4_proved

#print axioms MiklosPost.conjecture4_proved
#print axioms MiklosPost.published_conjecture4_proved
