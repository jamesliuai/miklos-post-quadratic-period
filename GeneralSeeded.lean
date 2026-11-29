module

public import GeneralStructure
public import GeneralCyclicBridge
public import GeneralBounds
public import AdditiveSeeded

@[expose] public section

/-!
Proof of the exact original Conjecture 4 of Miklós--Post (arXiv:2312.02426).
No restriction on the seed or preperiod, and no pairwise coprimality premise.
-/
namespace MiklosPost

open GeneralConnected GeneralCyclicBridge GeneralBounds

/-- The nonadditive case, for every valid sequence and its least eventual period. -/
theorem nonadditive_least_period_bound (A : Moves)
    (hg : Nat.gcd (Nat.gcd A.a A.b) A.c=1) (hadd : A.c≠A.a+A.b)
    (w : ℕ → Bool) (hw : Valid A w) (p : ℕ)
    (hmin : LeastEventuallyPeriodic w p) : p<A.c^2 := by
  classical
  by_contra hnot
  have hlarge : A.c^2≤p := Nat.le_of_not_gt hnot
  have hp : 0<p := hmin.1.1
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  obtain ⟨N,hv,htail⟩ := eventual_to_cyclic A w hw p hmin.1
  let v : ℕ → Bool := fun i => w (N+i)
  let C := cyclicConfig A p hp v hv
  letI : Fintype C.Zero := Fintype.ofFinite C.Zero
  have hgen : ∀ q : ZMod p, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c :=
    cyclicConfig_generation A hg p hp v hv
  have hper : ∀ δ : ZMod p, (∀ z, C.L (z+δ) ↔ C.L z) → δ=0 :=
    translation_period_eq_zero A p hp v hv w N htail hmin
  have ha := A.positive
  have hab := A.ab
  have hbc := A.bc
  have hc₃ : 3≤A.c := by omega
  have hpc : 2*A.c<p := by nlinarith
  have hab₀ : C.a+C.b≠0 := by
    change (A.a:ZMod p)+(A.b:ZMod p)≠0
    rw [← Nat.cast_add]
    exact cast_nat_ne_zero p (A.a+A.b) (by omega) (by omega)
  have hac₀ : C.a+C.c≠0 := by
    change (A.a:ZMod p)+(A.c:ZMod p)≠0
    rw [← Nat.cast_add]
    exact cast_nat_ne_zero p (A.a+A.c) (by omega) (by omega)
  have hbc₀ : C.b+C.c≠0 := by
    change (A.b:ZMod p)+(A.c:ZMod p)≠0
    rw [← Nat.cast_add]
    exact cast_nat_ne_zero p (A.b+A.c) (by omega) (by omega)
  obtain ⟨huV,huW,hvU,hvW,hwU,hwV⟩ := C.all_flags_of_primitive hgen hper hab₀ hac₀ hbc₀
  have hflags : C.CrossFlags := ⟨huV,huW,hvU,hvW,hwU,hwV⟩
  have hrigid : ∀ (P : Equiv.Perm C.Zero) (δ : ZMod p),
      (∀ x, (P x).val=x.val+δ) → P=1 :=
    cyclic_permutation_rigid A p hp v hv w N htail hmin
  obtain ⟨x₀⟩ := zero_nonempty C
  have hcard := C.snake_card_product hflags hgen hrigid x₀
  have hdensity := losing_card_bound p C
  have hU := U_order_ge_two A p C rfl rfl rfl hlarge hadd
  have hV := V_order_bound A p C rfl rfl rfl
  have hW := W_order_bound A p C rfl rfl rfl
  have hbound := GeneralSnakeProduct.nonadditive_numeric_bound
    A.a A.b A.c p (Fintype.card C.Zero) (orderOf C.U) (orderOf C.V) (orderOf C.W)
    ha hab hbc hp hU hcard hdensity hV hW
  omega

/-- Every seed for every coprime three-element subtraction set has least
positive eventual period strictly below the square of its greatest move. -/
theorem seeded_period_bound (A : Moves)
    (hg : Nat.gcd (Nat.gcd A.a A.b) A.c=1) (S : Fin A.c → Bool) :
    ∃ p, LeastEventuallyPeriodic (play A S) p ∧ p<A.c^2 := by
  by_cases hadd : A.c=A.a+A.b
  · obtain ⟨p,hp,_,_,hb⟩ := additive_seeded_period_bound A hg hadd S
    exact ⟨p,hp,hb⟩
  · obtain ⟨P,hP⟩ := play_eventually_periodic A S
    obtain ⟨p,hp,_⟩ := least_exists_of_period hP
    exact ⟨p,hp,nonadditive_least_period_bound A hg hadd (play A S) (play_valid A S) p hp⟩

/-- The exact original conjecture, with all hypotheses discharged. -/
theorem conjecture4_proved : Conjecture4 := seeded_period_bound

/-- The same exact result at the paper's nonnegative heap indices. -/
theorem published_conjecture4_proved : PublishedConjecture4 :=
  conjecture4_iff_published.mp conjecture4_proved

#print axioms nonadditive_least_period_bound
#print axioms seeded_period_bound
#print axioms conjecture4_proved
#print axioms published_conjecture4_proved

end MiklosPost
