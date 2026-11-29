module

public import SeedBridge
public import AdditiveLift

@[expose] public section

/-!
Complete proof of the ADDITIVE SUBCLASS of Miklós--Post Conjecture 4.
The extra premise `A.c = A.a + A.b` is explicit. This file does not prove
the original conjecture for arbitrary three-element subtraction sets.
-/
namespace MiklosPost

/-- For all seeds of a coprime additive triple, the least eventual period
has the stronger bound 4*p ≤ 3*c². No cyclicity assumption is made on the seed. -/
theorem additive_seeded_period_bound (A : Moves)
    (hg : Nat.gcd (Nat.gcd A.a A.b) A.c = 1)
    (hadd : A.c = A.a + A.b) (S : Fin A.c → Bool) :
    ∃ p, LeastEventuallyPeriodic (play A S) p ∧
      3*p ≤ (A.a+2*A.b)*(2*A.a+A.b) ∧
      4*p ≤ 3*A.c^2 ∧ p < A.c^2 := by
  obtain ⟨P,hP⟩ := play_eventually_periodic A S
  obtain ⟨N,hv,htail⟩ := eventual_to_cyclic A (play A S) (play_valid A S) P hP
  let v : ℕ → Bool := fun i => play A S (N+i)
  have hgab : Nat.gcd A.a A.b = 1 := by
    apply (Additive.additive_gcd_iff A.a A.b).mp
    simpa only [hadd] using hg
  have hr : ∀ n : ℤ, integerLift P v n =
      nand3 (integerLift P v (n-(A.a:ℤ)))
        (integerLift P v (n-(A.b:ℤ)))
        (integerLift P v (n-((A.a:ℤ)+(A.b:ℤ)))) := by
    intro n
    simpa only [hadd, Nat.cast_add] using cyclic_to_integer A P hP.1 v hv n
  have ha := A.positive
  have hab := A.ab
  obtain ⟨σ,hσpos,hσper,hσ₃,hσ₄,hσlt⟩ :=
    Additive.integer_additive_period (integerLift P v) A.a A.b ha (by omega) hgab hr
  have hσevent : EventuallyPeriodic (play A S) σ :=
    integer_period_to_eventual (play A S) P σ N v hσpos htail hσper
  obtain ⟨p,hp,hpσ⟩ := least_exists_of_period hσevent
  refine ⟨p,hp,?_,?_,?_⟩
  · omega
  · rw [hadd]
    omega
  · rw [hadd]
    omega

/-- Same subclass theorem, expressed at the paper's nonnegative heap indices. -/
theorem additive_published_period_bound (A : Moves)
    (hg : Nat.gcd (Nat.gcd A.a A.b) A.c = 1)
    (hadd : A.c = A.a + A.b) (S : Fin A.c → Bool) :
    ∃ p, LeastEventuallyPeriodic (paperPlay A S) p ∧
      3*p ≤ (A.a+2*A.b)*(2*A.a+A.b) ∧
      4*p ≤ 3*A.c^2 ∧ p < A.c^2 := by
  obtain ⟨p,hp,h₃,h₄,hlt⟩ := additive_seeded_period_bound A hg hadd S
  exact ⟨p, (leastEventuallyPeriodic_drop_iff (play A S) A.c p).mpr hp,h₃,h₄,hlt⟩

#print axioms additive_seeded_period_bound
#print axioms additive_published_period_bound

end MiklosPost
