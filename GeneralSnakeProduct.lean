module

public import Mathlib.Tactic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! Generic group-action and numerical lemmas for the three-snake proof.
All geometric, label, transitivity, and primitivity hypotheses are explicit.
-/
namespace MiklosPost.GeneralSnakeProduct

/-- A label invariant under a permutation is invariant under all integer powers. -/
theorem invariant_zpow {X Y : Type*} (U : Equiv.Perm X) (f : X → Y)
    (hf : ∀ x, f (U x) = f x) (m : ℤ) : ∀ x, f ((U^m) x) = f x := by
  have hi : ∀ x, f (U⁻¹ x) = f x := by
    intro x
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hf (U⁻¹ x)).symm
  induction m using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
      intro x
      simpa only [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hf]
  | pred n ih =>
      intro x
      simpa only [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, hi]

/-- Constancy of a label invariant under a jointly transitive triple. -/
theorem invariant_constant {X Y : Type*} (U V W : Equiv.Perm X) (f : X → Y)
    (hU : ∀ x, f (U x) = f x) (hV : ∀ x, f (V x) = f x)
    (hW : ∀ x, f (W x) = f x)
    (htrans : ∀ x y, ∃ m n k : ℤ, (U^m) ((V^n) ((W^k) x)) = y) :
    ∀ x y, f x = f y := by
  intro x y
  obtain ⟨m,n,k,h⟩ := htrans x y
  rw [← h, invariant_zpow U f hU, invariant_zpow V f hV, invariant_zpow W f hW]

/-- A commuting permutation fixing one point fixes the entire transitive orbit. -/
theorem perm_eq_one_of_fixed {X : Type*} (U V W R : Equiv.Perm X)
    (hRU : Commute R U) (hRV : Commute R V) (hRW : Commute R W)
    (htrans : ∀ x y, ∃ m n k : ℤ, (U^m) ((V^n) ((W^k) x)) = y)
    (x₀ : X) (hfix : R x₀ = x₀) : R = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨m,n,k,h⟩ := htrans x₀ x
  rw [← h]
  have h₁ := congrArg (fun P : Equiv.Perm X => P ((V^n) ((W^k) x₀)))
    (hRU.zpow_right m).eq
  have h₂ := congrArg (fun P : Equiv.Perm X => P ((W^k) x₀))
    (hRV.zpow_right n).eq
  have h₃ := congrArg (fun P : Equiv.Perm X => P x₀) (hRW.zpow_right k).eq
  simp only [Equiv.Perm.mul_apply] at h₁ h₂ h₃
  simp only [Equiv.Perm.one_apply]
  rw [h₁,h₂,h₃,hfix]

/-- If a commuting permutation preserves every step label, its residue
 displacement is constant; primitive translation rigidity makes it identity. -/
theorem label_preserving_perm_eq_one {X G : Type*} [AddCommGroup G]
    (val : X → G) (U V W R : Equiv.Perm X) (du dv dw : X → G)
    (hU : ∀ x, val (U x) = val x + du x)
    (hV : ∀ x, val (V x) = val x + dv x)
    (hW : ∀ x, val (W x) = val x + dw x)
    (hRU : Commute R U) (hRV : Commute R V) (hRW : Commute R W)
    (hdu : ∀ x, du (R x) = du x) (hdv : ∀ x, dv (R x) = dv x)
    (hdw : ∀ x, dw (R x) = dw x)
    (htrans : ∀ x y, ∃ m n k : ℤ, (U^m) ((V^n) ((W^k) x)) = y)
    (hrigid : ∀ (P : Equiv.Perm X) (δ : G),
      (∀ x, val (P x) = val x + δ) → P = 1) (x₀ : X) : R = 1 := by
  let Δ := fun x => val (R x) - val x
  have hdU : ∀ x, Δ (U x) = Δ x := by
    intro x
    have hc := congrArg (fun P : Equiv.Perm X => P x) hRU.eq
    simp only [Equiv.Perm.mul_apply] at hc
    dsimp [Δ]
    rw [hc,hU,hU,hdu]
    abel
  have hdV : ∀ x, Δ (V x) = Δ x := by
    intro x
    have hc := congrArg (fun P : Equiv.Perm X => P x) hRV.eq
    simp only [Equiv.Perm.mul_apply] at hc
    dsimp [Δ]
    rw [hc,hV,hV,hdv]
    abel
  have hdW : ∀ x, Δ (W x) = Δ x := by
    intro x
    have hc := congrArg (fun P : Equiv.Perm X => P x) hRW.eq
    simp only [Equiv.Perm.mul_apply] at hc
    dsimp [Δ]
    rw [hc,hW,hW,hdw]
    abel
  apply hrigid R (Δ x₀)
  intro x
  have h := invariant_constant U V W Δ hdU hdV hdW htrans x x₀
  dsimp [Δ] at h ⊢
  rw [sub_eq_iff_eq_add] at h
  simpa only [add_comm] using h

/-- A mixed identity makes its first factor preserve its own label,
provided the other factors already preserve that label. -/
theorem mixed_own_label {X Y : Type*} (U V W : Equiv.Perm X) (f : X → Y)
    (hV : ∀ x, f (V x) = f x) (hW : ∀ x, f (W x) = f x)
    (m n k : ℤ) (hmix : U^m*V^n*W^k=1) :
    ∀ x, f ((U^m) x) = f x := by
  have he : U^m=(V^n*W^k)⁻¹ := eq_inv_of_mul_eq_one_left (by
    simpa only [mul_assoc] using hmix)
  intro x
  rw [he,mul_inv_rev,Equiv.Perm.mul_apply,← zpow_neg,← zpow_neg]
  rw [invariant_zpow W f hW,invariant_zpow V f hV]

/-- Under cross-label invariance, primitive translation rigidity splits
any mixed relation into three pure relations. -/
theorem mixed_relation_splits {X G : Type*} [AddCommGroup G]
    (val : X → G) (U V W : Equiv.Perm X) (du dv dw : X → G)
    (hU : ∀ x, val (U x) = val x + du x)
    (hV : ∀ x, val (V x) = val x + dv x)
    (hW : ∀ x, val (W x) = val x + dw x)
    (hUV : Commute U V) (hUW : Commute U W) (hVW : Commute V W)
    (huV : ∀ x, du (V x) = du x) (huW : ∀ x, du (W x) = du x)
    (hvU : ∀ x, dv (U x) = dv x) (hvW : ∀ x, dv (W x) = dv x)
    (hwU : ∀ x, dw (U x) = dw x) (hwV : ∀ x, dw (V x) = dw x)
    (htrans : ∀ x y, ∃ m n k : ℤ, (U^m) ((V^n) ((W^k) x)) = y)
    (hrigid : ∀ (P : Equiv.Perm X) (δ : G),
      (∀ x, val (P x) = val x + δ) → P = 1)
    (x₀ : X) (m n k : ℤ) (hmix : U^m*V^n*W^k=1) :
    U^m=1 ∧ V^n=1 ∧ W^k=1 := by
  have hrot : V^n*W^k*U^m=1 := by
    have hh := congrArg (fun P : Equiv.Perm X => (U^m)⁻¹*P*(U^m)) hmix
    group at hh
    exact hh
  have hrot' : W^k*U^m*V^n=1 := by
    have hh := congrArg (fun P : Equiv.Perm X => (V^n)⁻¹*P*(V^n)) hrot
    group at hh
    exact hh
  refine ⟨?_,?_,?_⟩
  · exact label_preserving_perm_eq_one val U V W (U^m) du dv dw hU hV hW
      ((Commute.refl U).zpow_left m) (hUV.zpow_left m) (hUW.zpow_left m)
      (mixed_own_label U V W du huV huW m n k hmix)
      (invariant_zpow U dv hvU m) (invariant_zpow U dw hwU m)
      htrans hrigid x₀
  · exact label_preserving_perm_eq_one val U V W (V^n) du dv dw hU hV hW
      (hUV.symm.zpow_left n) ((Commute.refl V).zpow_left n) (hVW.zpow_left n)
      (invariant_zpow V du huV n)
      (mixed_own_label V W U dv hvW hvU n k m hrot)
      (invariant_zpow V dw hwV n) htrans hrigid x₀
  · exact label_preserving_perm_eq_one val U V W (W^k) du dv dw hU hV hW
      (hUW.symm.zpow_left k) (hVW.symm.zpow_left k) ((Commute.refl W).zpow_left k)
      (invariant_zpow W du huW k) (invariant_zpow W dv hvW k)
      (mixed_own_label W U V dw hwU hwV k m n hrot')
      htrans hrigid x₀

/-- Distinct positive omitted moves cannot support opposite nonzero Boolean
branch changes when their weighted changes are exactly equal. -/
theorem distinct_boolean_changes (r s : ℤ) (hr : 0 < r) (hs : 0 < s)
    (hne : r ≠ s) (u u' v v' : Bool)
    (h : r*((u'.toNat:ℤ)-u.toNat) = s*((v'.toNat:ℤ)-v.toNat)) :
    u'=u ∧ v'=v := by
  cases u <;> cases u' <;> cases v <;> cases v' <;> norm_num at * <;> omega

lemma fin_eq_of_int_dvd_sub (L : ℕ) (x y : Fin L)
    (h : (L:ℤ) ∣ (x.val:ℤ)-y.val) : x=y := by
  have hm : (x.val:ℤ) % L = (y.val:ℤ) % L :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  have hx : (x.val:ℤ) < L := by exact_mod_cast x.isLt
  have hy : (y.val:ℤ) < L := by exact_mod_cast y.isLt
  rw [Int.emod_eq_of_lt (by omega) hx, Int.emod_eq_of_lt (by omega) hy] at hm
  apply Fin.ext
  exact_mod_cast hm

abbrev Triple := ℤ × ℤ × ℤ

def finTriple (L₀ L₁ L₂ : ℕ) (x : Fin L₀ × Fin L₁ × Fin L₂) : Triple :=
  (x.1.val,x.2.1.val,x.2.2.val)

/-- The rectangular stabilizer gives the exact product cardinality. -/
theorem cardinality_of_rectangular_stabilizer {X : Type*} [Fintype X]
    (act : Triple → Equiv.Perm X)
    (hzero : act 0 = 1) (hadd : ∀ g h, act (g+h) = act g * act h)
    (x₀ : X) (htrans : ∀ x, ∃ g, act g x₀ = x)
    (L₀ L₁ L₂ : ℕ) (h₀ : 0<L₀) (h₁ : 0<L₁) (h₂ : 0<L₂)
    (hrect : ∀ g, act g x₀ = x₀ ↔
      (L₀:ℤ) ∣ g.1 ∧ (L₁:ℤ) ∣ g.2.1 ∧ (L₂:ℤ) ∣ g.2.2) :
    Fintype.card X = L₀*L₁*L₂ := by
  let f := fun x : Fin L₀ × Fin L₁ × Fin L₂ => act (finTriple L₀ L₁ L₂ x) x₀
  have hinj : Function.Injective f := by
    intro x y hxy
    let r := finTriple L₀ L₁ L₂ x
    let s := finTriple L₀ L₁ L₂ y
    have hfix : act (r-s) x₀ = x₀ := by
      calc
        act (r-s) x₀ = act (-s+r) x₀ := by congr 1; abel
        _ = act (-s) (act r x₀) := by rw [hadd]; rfl
        _ = act (-s) (act s x₀) := by exact congrArg (act (-s)) hxy
        _ = act (-s+s) x₀ := by rw [hadd]; rfl
        _ = x₀ := by simp [hzero]
    obtain ⟨hd₀,hd₁,hd₂⟩ := (hrect (r-s)).mp hfix
    have hx₀ : x.1=y.1 := fin_eq_of_int_dvd_sub L₀ x.1 y.1 hd₀
    have hx₁ : x.2.1=y.2.1 := fin_eq_of_int_dvd_sub L₁ x.2.1 y.2.1 hd₁
    have hx₂ : x.2.2=y.2.2 := fin_eq_of_int_dvd_sub L₂ x.2.2 y.2.2 hd₂
    exact Prod.ext hx₀ (Prod.ext hx₁ hx₂)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨g,hg⟩ := htrans x
    have hp₀ : (0:ℤ)<L₀ := by exact_mod_cast h₀
    have hp₁ : (0:ℤ)<L₁ := by exact_mod_cast h₁
    have hp₂ : (0:ℤ)<L₂ := by exact_mod_cast h₂
    let r₀ : Fin L₀ := ⟨(g.1 % L₀).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt hp₀))).mpr (Int.emod_lt_of_pos _ hp₀)⟩
    let r₁ : Fin L₁ := ⟨(g.2.1 % L₁).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt hp₁))).mpr (Int.emod_lt_of_pos _ hp₁)⟩
    let r₂ : Fin L₂ := ⟨(g.2.2 % L₂).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt hp₂))).mpr (Int.emod_lt_of_pos _ hp₂)⟩
    let r := finTriple L₀ L₁ L₂ (r₀,r₁,r₂)
    have hr₀ : r.1=g.1%L₀ := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp₀))
    have hr₁ : r.2.1=g.2.1%L₁ := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp₁))
    have hr₂ : r.2.2=g.2.2%L₂ := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp₂))
    have hfix : act (r-g) x₀ = x₀ := by
      apply (hrect (r-g)).mpr
      refine ⟨?_,?_,?_⟩
      · change (L₀:ℤ) ∣ r.1-g.1
        rw [hr₀]
        refine ⟨-(g.1/L₀),?_⟩
        have h := Int.emod_add_mul_ediv g.1 L₀
        nlinarith
      · change (L₁:ℤ) ∣ r.2.1-g.2.1
        rw [hr₁]
        refine ⟨-(g.2.1/L₁),?_⟩
        have h := Int.emod_add_mul_ediv g.2.1 L₁
        nlinarith
      · change (L₂:ℤ) ∣ r.2.2-g.2.2
        rw [hr₂]
        refine ⟨-(g.2.2/L₂),?_⟩
        have h := Int.emod_add_mul_ediv g.2.2 L₂
        nlinarith
    refine ⟨(r₀,r₁,r₂),?_⟩
    change act r x₀ = x
    calc
      act r x₀ = act (g+(r-g)) x₀ := by rw [show g+(r-g)=r by abel]
      _ = act g (act (r-g) x₀) := by rw [hadd]; rfl
      _ = act g x₀ := by rw [hfix]
      _ = x := hg
  have hc := Fintype.card_of_bijective (And.intro hinj hsurj)
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  nlinarith

noncomputable def tripleAct {X : Type*} (U V W : Equiv.Perm X)
    (g : Triple) : Equiv.Perm X := U^g.1*V^g.2.1*W^g.2.2

lemma tripleAct_zero {X : Type*} (U V W : Equiv.Perm X) :
    tripleAct U V W 0 = 1 := by simp [tripleAct]

lemma tripleAct_add {X : Type*} (U V W : Equiv.Perm X)
    (hUV : Commute U V) (hUW : Commute U W) (hVW : Commute V W)
    (g h : Triple) : tripleAct U V W (g+h) = tripleAct U V W g * tripleAct U V W h := by
  simp only [tripleAct, Prod.fst_add, Prod.snd_add, zpow_add]
  have h₁ := (hUV.zpow_zpow h.1 g.2.1).eq
  have h₂ := (hUW.zpow_zpow h.1 g.2.2).eq
  have h₃ := (hVW.zpow_zpow h.2.1 g.2.2).eq
  calc
    (U^g.1*U^h.1)*(V^g.2.1*V^h.2.1)*(W^g.2.2*W^h.2.2) =
      U^g.1*(U^h.1*V^g.2.1)*V^h.2.1*W^g.2.2*W^h.2.2 := by group
    _ = U^g.1*(V^g.2.1*U^h.1)*V^h.2.1*W^g.2.2*W^h.2.2 := by rw [h₁]
    _ = U^g.1*V^g.2.1*U^h.1*(V^h.2.1*W^g.2.2)*W^h.2.2 := by group
    _ = U^g.1*V^g.2.1*U^h.1*(W^g.2.2*V^h.2.1)*W^h.2.2 := by rw [h₃]
    _ = U^g.1*V^g.2.1*(U^h.1*W^g.2.2)*V^h.2.1*W^h.2.2 := by group
    _ = U^g.1*V^g.2.1*(W^g.2.2*U^h.1)*V^h.2.1*W^h.2.2 := by rw [h₂]
    _ = U^g.1*V^g.2.1*W^g.2.2*(U^h.1*V^h.2.1*W^h.2.2) := by group

/-- Prop-valued invariant-label constancy supplies the orbit transitivity
needed by the product argument. -/
theorem triple_transitive_of_invariant_labels {X : Type*}
    (U V W : Equiv.Perm X)
    (hUV : Commute U V) (hUW : Commute U W) (hVW : Commute V W)
    (hlabels : ∀ (f : X → Prop),
      (∀ x, f (U x) = f x) → (∀ x, f (V x) = f x) →
      (∀ x, f (W x) = f x) → ∀ x y, f x = f y) :
    ∀ x y, ∃ m n k : ℤ, (U^m) ((V^n) ((W^k) x)) = y := by
  intro x₀ y
  let act := tripleAct U V W
  have hadd : ∀ g h, act (g+h) = act g * act h := tripleAct_add U V W hUV hUW hVW
  have hzero : act 0 = 1 := tripleAct_zero U V W
  let reachable := fun x => ∃ g, act g x₀ = x
  have hr : ∀ h x, reachable (act h x) ↔ reachable x := by
    intro h x
    constructor
    · rintro ⟨g,hg⟩
      refine ⟨-h+g,?_⟩
      change act (-h+g) x₀ = x
      rw [hadd,Equiv.Perm.mul_apply,hg,← Equiv.Perm.mul_apply,← hadd]
      simp [act,tripleAct]
    · rintro ⟨g,hg⟩
      refine ⟨h+g,?_⟩
      change act (h+g) x₀ = act h x
      rw [hadd,Equiv.Perm.mul_apply,hg]
  have hrU : ∀ x, reachable (U x) = reachable x := by
    intro x; apply propext
    simpa only [act,tripleAct,zpow_one,zpow_zero,mul_one] using hr (1,0,0) x
  have hrV : ∀ x, reachable (V x) = reachable x := by
    intro x; apply propext
    simpa only [act,tripleAct,zpow_one,zpow_zero,mul_one,one_mul] using hr (0,1,0) x
  have hrW : ∀ x, reachable (W x) = reachable x := by
    intro x; apply propext
    simpa only [act,tripleAct,zpow_one,zpow_zero,mul_one,one_mul] using hr (0,0,1) x
  have hroot : reachable x₀ := ⟨0,by simp [act,tripleAct]⟩
  have heq := hlabels reachable hrU hrV hrW x₀ y
  rw [heq] at hroot
  obtain ⟨g,hg⟩ := hroot
  exact ⟨g.1,g.2.1,g.2.2,by simpa only [act,tripleAct,Equiv.Perm.mul_apply] using hg⟩

/-- The full generic product-order conclusion, with the actual primitive
translation rigidity and six cross-step invariances as explicit inputs. -/
theorem card_eq_product_orders {X G : Type*} [Fintype X] [AddCommGroup G]
    (val : X → G) (U V W : Equiv.Perm X) (du dv dw : X → G)
    (hU : ∀ x, val (U x) = val x + du x)
    (hV : ∀ x, val (V x) = val x + dv x)
    (hW : ∀ x, val (W x) = val x + dw x)
    (hUV : Commute U V) (hUW : Commute U W) (hVW : Commute V W)
    (huV : ∀ x, du (V x) = du x) (huW : ∀ x, du (W x) = du x)
    (hvU : ∀ x, dv (U x) = dv x) (hvW : ∀ x, dv (W x) = dv x)
    (hwU : ∀ x, dw (U x) = dw x) (hwV : ∀ x, dw (V x) = dw x)
    (htrans : ∀ x y, ∃ m n k : ℤ, (U^m) ((V^n) ((W^k) x)) = y)
    (hrigid : ∀ (P : Equiv.Perm X) (δ : G),
      (∀ x, val (P x) = val x + δ) → P = 1) (x₀ : X) :
    Fintype.card X = orderOf U * orderOf V * orderOf W := by
  apply cardinality_of_rectangular_stabilizer (tripleAct U V W)
    (tripleAct_zero U V W) (tripleAct_add U V W hUV hUW hVW) x₀
  · intro x
    obtain ⟨m,n,k,h⟩ := htrans x₀ x
    exact ⟨(m,n,k),by simpa only [tripleAct,Equiv.Perm.mul_apply] using h⟩
  · exact orderOf_pos U
  · exact orderOf_pos V
  · exact orderOf_pos W
  · intro g
    constructor
    · intro hfix
      have hcU : Commute (tripleAct U V W g) U :=
        (((Commute.refl U).zpow_left g.1).mul_left (hUV.symm.zpow_left g.2.1)).mul_left
          (hUW.symm.zpow_left g.2.2)
      have hcV : Commute (tripleAct U V W g) V :=
        ((hUV.zpow_left g.1).mul_left ((Commute.refl V).zpow_left g.2.1)).mul_left
          (hVW.symm.zpow_left g.2.2)
      have hcW : Commute (tripleAct U V W g) W :=
        ((hUW.zpow_left g.1).mul_left (hVW.zpow_left g.2.1)).mul_left
          ((Commute.refl W).zpow_left g.2.2)
      have hid := perm_eq_one_of_fixed U V W (tripleAct U V W g) hcU hcV hcW htrans x₀ hfix
      obtain ⟨hu,hv,hw⟩ := mixed_relation_splits val U V W du dv dw hU hV hW
        hUV hUW hVW huV huW hvU hvW hwU hwV htrans hrigid x₀
        g.1 g.2.1 g.2.2 hid
      exact ⟨orderOf_dvd_iff_zpow_eq_one.mpr hu,
        orderOf_dvd_iff_zpow_eq_one.mpr hv,orderOf_dvd_iff_zpow_eq_one.mpr hw⟩
    · rintro ⟨hu,hv,hw⟩
      simp only [tripleAct,orderOf_dvd_iff_zpow_eq_one.mp hu,
        orderOf_dvd_iff_zpow_eq_one.mp hv,orderOf_dvd_iff_zpow_eq_one.mp hw,
        one_mul,Equiv.Perm.one_apply]

/-- The numerical contradiction once the three independent orbit orders,
independence density, and two positive winding bounds are established. -/
theorem nonadditive_numeric_bound (a b c p K L₀ L₁ L₂ : ℕ)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hp : 0<p)
    (hL₀ : 2≤L₀) (hcard : K=L₀*L₁*L₂) (hdensity : 2*K≤p)
    (hwind₁ : p≤L₁*(a+c)) (hwind₂ : p≤L₂*(b+c)) : p<c^2 := by
  have hfour : 4*(L₁*L₂) ≤ p := by nlinarith [Nat.mul_le_mul_right (L₁*L₂) hL₀]
  have hsq : p*p ≤ (L₁*L₂)*((a+c)*(b+c)) := by
    calc
      p*p ≤ (L₁*(a+c))*(L₂*(b+c)) := Nat.mul_le_mul hwind₁ hwind₂
      _ = (L₁*L₂)*((a+c)*(b+c)) := by ring
  have hm := Nat.mul_le_mul_right ((a+c)*(b+c)) hfour
  have hprod : (a+c)*(b+c) < 4*c^2 := by nlinarith
  nlinarith

#print axioms triple_transitive_of_invariant_labels
#print axioms card_eq_product_orders
#print axioms mixed_relation_splits
#print axioms invariant_zpow
#print axioms label_preserving_perm_eq_one
#print axioms cardinality_of_rectangular_stabilizer
#print axioms nonadditive_numeric_bound
end MiklosPost.GeneralSnakeProduct
