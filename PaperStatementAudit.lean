module

public import GeneralSeeded

@[expose] public section

/- Independent statement uses a function on actual integer heap sizes.
   No project recurrence or period predicate appears in its statement. -/
namespace PaperStatementAudit

theorem original_integer_recurrence
    (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (w : ℤ → Bool)
    (rule : ∀ n : ℤ, 0 ≤ n →
      (w n = false ↔ w (n-a) = true ∧ w (n-b) = true ∧ w (n-c) = true)) :
    ∃ p : ℕ, 0 < p ∧ p < c^2 ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → w ((n:ℤ)+p) = w n) ∧
      (∀ q : ℕ, 0 < q →
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n → w ((n:ℤ)+q) = w n) → p ≤ q) := by
  let A : MiklosPost.Moves := ⟨a,b,c,ha,hab,hbc⟩
  let v : ℕ → Bool := fun n => w ((n:ℤ)-c)
  have hv : MiklosPost.Valid A v := by
    intro n hn
    change c ≤ n at hn
    have h := rule ((n:ℤ)-c) (by omega)
    have hna : ((n-a:ℕ):ℤ)-c = (n:ℤ)-c-a := by omega
    have hnb : ((n-b:ℕ):ℤ)-c = (n:ℤ)-c-b := by omega
    have hnc : ((n-c:ℕ):ℤ)-c = (n:ℤ)-c-c := by omega
    change w ((n:ℤ)-c) = MiklosPost.nand3
      (w (((n-a:ℕ):ℤ)-c)) (w (((n-b:ℕ):ℤ)-c)) (w (((n-c:ℕ):ℤ)-c))
    rw [hna,hnb,hnc]
    cases h0 : w ((n:ℤ)-c) <;>
      cases h1 : w ((n:ℤ)-c-a) <;>
      cases h2 : w ((n:ℤ)-c-b) <;>
      cases h3 : w ((n:ℤ)-c-c) <;> simp_all [MiklosPost.nand3]
  have veq : v = MiklosPost.play A (fun i => v i) :=
    funext (MiklosPost.valid_eq_play A v hv)
  obtain ⟨p,hp,hbound⟩ := MiklosPost.seeded_period_bound A hg (fun i => v i)
  rw [← veq] at hp
  have transfer (q : ℕ) : MiklosPost.EventuallyPeriodic v q ↔
      0 < q ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → w ((n:ℤ)+q) = w n := by
    constructor
    · rintro ⟨hq,N,hN⟩
      refine ⟨hq,N,?_⟩
      intro n hn
      have h := hN (n+c) (by omega)
      change w (((n+c+q:ℕ):ℤ)-c) = w (((n+c:ℕ):ℤ)-c) at h
      convert h using 1 <;> congr 1 <;> omega
    · rintro ⟨hq,N,hN⟩
      refine ⟨hq,N+c,?_⟩
      intro n hn
      have h := hN (n-c) (by omega)
      have he : ((n-c:ℕ):ℤ) = (n:ℤ)-c := by omega
      simpa [v,Nat.cast_add,he,sub_add_eq_add_sub] using h
  exact ⟨p,hp.1.1,hbound,(transfer p).mp hp.1 |>.2,
    fun q hq hN => hp.2 q ((transfer q).mpr ⟨hq,hN⟩)⟩

/- Every c-bit seed actually has an integer-indexed realization satisfying
   the independent recurrence above; its hypotheses are not vacuous. -/
theorem every_seed_has_original_recurrence
    (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (S : Fin c → Bool) :
    ∃ w : ℤ → Bool,
      (∀ i : Fin c, w ((i.val:ℤ)-c) = S i) ∧
      (∀ n : ℤ, 0 ≤ n →
        (w n = false ↔ w (n-a) = true ∧ w (n-b) = true ∧ w (n-c) = true)) := by
  let A : MiklosPost.Moves := ⟨a,b,c,ha,hab,hbc⟩
  let w : ℤ → Bool := fun n => MiklosPost.play A S (n+c).toNat
  refine ⟨w,?_,?_⟩
  · intro i
    have he : (((i.val:ℤ)-c)+c).toNat = i.val := by omega
    change MiklosPost.play A S _ = S i
    rw [he]
    exact MiklosPost.play_seed A S i
  · intro n hn
    have hr := MiklosPost.play_valid A S (n+c).toNat (by change c ≤ _; omega)
    have ea : (n+c).toNat-a = (n-a+c).toNat := by omega
    have eb : (n+c).toNat-b = (n-b+c).toNat := by omega
    have ec : (n+c).toNat-c = (n-c+c).toNat := by omega
    change MiklosPost.play A S (n+c).toNat = MiklosPost.nand3
      (MiklosPost.play A S ((n+c).toNat-a))
      (MiklosPost.play A S ((n+c).toNat-b))
      (MiklosPost.play A S ((n+c).toNat-c)) at hr
    rw [ea,eb,ec] at hr
    change w n = MiklosPost.nand3 (w (n-a)) (w (n-b)) (w (n-c)) at hr
    rw [hr]
    cases w (n-a) <;> cases w (n-b) <;> cases w (n-c) <;>
      decide

#check original_integer_recurrence
#check every_seed_has_original_recurrence
#print axioms original_integer_recurrence
#print axioms every_seed_has_original_recurrence
#print axioms MiklosPost.conjecture4_proved
#print axioms MiklosPost.published_conjecture4_proved

end PaperStatementAudit
