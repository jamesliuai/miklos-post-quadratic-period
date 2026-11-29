module

public import Mathlib.Tactic

@[expose] public section

namespace MiklosPost.Additive

/-- A bi-infinite NOR solution on the additive square lattice. -/
structure Config where
  L : ℤ → ℤ → Prop
  rule : ∀ x y, L x y ↔ ¬L (x-1) y ∧ ¬L x (y-1) ∧ ¬L (x-1) (y-1)

abbrev Point := ℤ × ℤ
abbrev Zero (C : Config) := {p : Point // C.L p.1 p.2}

namespace Config

lemma forbidden_backward (C : Config) {x y : ℤ} (h : C.L x y) :
    ¬C.L (x-1) y ∧ ¬C.L x (y-1) ∧ ¬C.L (x-1) (y-1) := (C.rule x y).mp h

lemma forbidden_forward (C : Config) {x y : ℤ} (h : C.L x y) :
    ¬C.L (x+1) y ∧ ¬C.L x (y+1) ∧ ¬C.L (x+1) (y+1) := by
  constructor
  · intro hx
    have hf := (C.rule (x+1) y).mp hx
    exact hf.1 (by simpa using h)
  constructor
  · intro hy
    have hf := (C.rule x (y+1)).mp hy
    exact hf.2.1 (by simpa using h)
  · intro hxy
    have hf := (C.rule (x+1) (y+1)).mp hxy
    exact hf.2.2 (by simpa using h)

lemma cover (C : Config) (x y : ℤ) :
    C.L x y ∨ C.L (x-1) y ∨ C.L x (y-1) ∨ C.L (x-1) (y-1) := by
  have hr := C.rule x y
  tauto

lemma snake_right_iff (C : Config) {x y : ℤ} (h : C.L x y) :
    C.L (x+2) (y+1) ↔ ¬C.L (x+2) y := by
  have hf := C.forbidden_forward h
  have he : x+2-1=x+1 := by omega
  constructor
  · intro hs
    have hb := (C.rule (x+2) (y+1)).mp hs
    simpa using hb.2.1
  · intro hs
    apply (C.rule (x+2) (y+1)).mpr
    simpa only [he, add_sub_cancel_right] using And.intro hf.2.2 (And.intro hs hf.1)

lemma snake_left_iff (C : Config) {x y : ℤ} (h : C.L x y) :
    C.L (x-2) (y-1) ↔ ¬C.L (x-2) y := by
  have hb := C.forbidden_backward h
  have he : x-1-1=x-2 := by omega
  constructor
  · intro hs ht
    have hf := C.forbidden_forward hs
    exact hf.2.1 (by simpa using ht)
  · intro hs
    have hc := C.cover (x-1) y
    simp only [he] at hc
    tauto

/-- Coordinate swap, used to obtain the second snake without duplicating proofs. -/
def swap (C : Config) : Config where
  L x y := C.L y x
  rule x y := by
    have h := C.rule y x
    tauto

@[simp] lemma swap_L (C : Config) (x y : ℤ) : C.swap.L x y ↔ C.L y x := Iff.rfl

lemma cosnake_right_iff (C : Config) {x y : ℤ} (h : C.L x y) :
    C.L (x+1) (y+2) ↔ ¬C.L x (y+2) := C.swap.snake_right_iff h

lemma cosnake_left_iff (C : Config) {x y : ℤ} (h : C.L x y) :
    C.L (x-1) (y-2) ↔ ¬C.L x (y-2) := C.swap.snake_left_iff h


noncomputable def Sfun (C : Config) (z : Zero C) : Zero C := by
  classical
  exact if h : C.L (z.val.1+2) z.val.2 then
    ⟨(z.val.1+2,z.val.2),h⟩
  else ⟨(z.val.1+2,z.val.2+1),(C.snake_right_iff z.property).mpr h⟩

noncomputable def Sinvfun (C : Config) (z : Zero C) : Zero C := by
  classical
  exact if h : C.L (z.val.1-2) z.val.2 then
    ⟨(z.val.1-2,z.val.2),h⟩
  else ⟨(z.val.1-2,z.val.2-1),(C.snake_left_iff z.property).mpr h⟩

lemma Sinvfun_Sfun (C : Config) (z : Zero C) : C.Sinvfun (C.Sfun z) = z := by
  classical
  rcases z with ⟨⟨x,y⟩,hz⟩
  by_cases hs : C.L (x+2) y
  · simp [Sfun, Sinvfun, hs, hz]
  · have hf := C.forbidden_forward hz
    simp [Sfun, Sinvfun, hs, hf.2.1]

lemma Sfun_Sinvfun (C : Config) (z : Zero C) : C.Sfun (C.Sinvfun z) = z := by
  classical
  rcases z with ⟨⟨x,y⟩,hz⟩
  by_cases hs : C.L (x-2) y
  · simp [Sfun, Sinvfun, hs, hz]
  · have hf := C.forbidden_backward hz
    simp [Sfun, Sinvfun, hs, hf.2.1]

noncomputable def S (C : Config) : Equiv.Perm (Zero C) where
  toFun := C.Sfun
  invFun := C.Sinvfun
  left_inv := C.Sinvfun_Sfun
  right_inv := C.Sfun_Sinvfun

/-- Swap coordinates on the zero set. -/
def swapZero (C : Config) : Zero C ≃ Zero C.swap where
  toFun z := ⟨(z.val.2,z.val.1),z.property⟩
  invFun z := ⟨(z.val.2,z.val.1),z.property⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl

noncomputable def T (C : Config) : Equiv.Perm (Zero C) :=
  C.swapZero.trans (C.swap.S.trans C.swapZero.symm)

lemma S_short (C : Config) (z : Zero C) (h : C.L (z.val.1+2) z.val.2) :
    (C.S z).val = (z.val.1+2,z.val.2) := by
  classical
  simp [S, Sfun, h]

lemma S_long (C : Config) (z : Zero C) (h : ¬C.L (z.val.1+2) z.val.2) :
    (C.S z).val = (z.val.1+2,z.val.2+1) := by
  classical
  simp [S, Sfun, h]

lemma T_short (C : Config) (z : Zero C) (h : C.L z.val.1 (z.val.2+2)) :
    (C.T z).val = (z.val.1,z.val.2+2) := by
  classical
  simp [T, S, Sfun, swapZero, swap, h]

lemma T_long (C : Config) (z : Zero C) (h : ¬C.L z.val.1 (z.val.2+2)) :
    (C.T z).val = (z.val.1+1,z.val.2+2) := by
  classical
  simp [T, S, Sfun, swapZero, swap, h]

lemma S_step (C : Config) (z : Zero C) :
    (C.S z).val = (z.val.1+2,z.val.2) ∨
    (C.S z).val = (z.val.1+2,z.val.2+1) := by
  classical
  by_cases h : C.L (z.val.1+2) z.val.2
  · exact Or.inl (C.S_short z h)
  · exact Or.inr (C.S_long z h)

lemma T_step (C : Config) (z : Zero C) :
    (C.T z).val = (z.val.1,z.val.2+2) ∨
    (C.T z).val = (z.val.1+1,z.val.2+2) := by
  classical
  by_cases h : C.L z.val.1 (z.val.2+2)
  · exact Or.inl (C.T_short z h)
  · exact Or.inr (C.T_long z h)


lemma S_target (C : Config) (z : Zero C) (p : Point) (hp : C.L p.1 p.2)
    (hshape : p = (z.val.1+2,z.val.2) ∨ p = (z.val.1+2,z.val.2+1)) :
    (C.S z).val = p := by
  rcases hshape with h | h
  · subst p
    exact C.S_short z hp
  · subst p
    exact C.S_long z ((C.snake_right_iff z.property).mp hp)

lemma T_target (C : Config) (z : Zero C) (p : Point) (hp : C.L p.1 p.2)
    (hshape : p = (z.val.1,z.val.2+2) ∨ p = (z.val.1+1,z.val.2+2)) :
    (C.T z).val = p := by
  rcases hshape with h | h
  · subst p
    exact C.T_short z hp
  · subst p
    exact C.T_long z ((C.cosnake_right_iff z.property).mp hp)

lemma S_data (C : Config) (z : Zero C) :
    ∃ d : ℤ, (d=0 ∨ d=1) ∧ (C.S z).val = (z.val.1+2,z.val.2+d) := by
  rcases C.S_step z with h | h
  · exact ⟨0, Or.inl rfl, by simpa using h⟩
  · exact ⟨1, Or.inr rfl, h⟩

lemma T_data (C : Config) (z : Zero C) :
    ∃ e : ℤ, (e=0 ∨ e=1) ∧ (C.T z).val = (z.val.1+e,z.val.2+2) := by
  rcases C.T_step z with h | h
  · exact ⟨0, Or.inl rfl, by simpa using h⟩
  · exact ⟨1, Or.inr rfl, h⟩

/-- The local parallelogram shared by the two snake successors. -/
lemma parallelogram (C : Config) {x y d e : ℤ}
    (hz : C.L x y) (hs : C.L (x+2) (y+d)) (ht : C.L (x+e) (y+2))
    (hd : d=0 ∨ d=1) (he : e=0 ∨ e=1) : C.L (x+2+e) (y+2+d) := by
  have hfz := C.forbidden_forward hz
  have hfs := C.forbidden_forward hs
  have hft := C.forbidden_forward ht
  apply (C.rule _ _).mpr
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl
  · convert And.intro hft.1 (And.intro hfs.2.1 hfz.2.2) using 1 <;> ring_nf
  · convert And.intro hft.1 (And.intro hfs.2.2 hfs.2.1) using 1 <;> ring_nf
  · convert And.intro hft.2.2 (And.intro hfs.2.1 hft.1) using 1 <;> ring_nf
  · convert And.intro hft.2.2 (And.intro hfs.2.2 hfs.2.1) using 1 <;> ring_nf

lemma S_T_apply (C : Config) (z : Zero C) : C.S (C.T z) = C.T (C.S z) := by
  obtain ⟨d,hd,hs⟩ := C.S_data z
  obtain ⟨e,he,ht⟩ := C.T_data z
  have hzs : C.L (z.val.1+2) (z.val.2+d) := by
    have h := (C.S z).property
    simpa only [hs] using h
  have hzt : C.L (z.val.1+e) (z.val.2+2) := by
    have h := (C.T z).property
    simpa only [ht] using h
  let p : Point := (z.val.1+2+e,z.val.2+2+d)
  have hp : C.L p.1 p.2 := C.parallelogram z.property hzs hzt hd he
  apply Subtype.ext
  trans p
  · apply C.S_target (C.T z) p hp
    rcases hd with rfl | rfl
    · left; rw [ht]; dsimp [p]; congr 1 <;> omega
    · right; rw [ht]; dsimp [p]; congr 1 <;> omega
  · symm
    apply C.T_target (C.S z) p hp
    rcases he with rfl | rfl
    · left; rw [hs]; dsimp [p]; congr 1 <;> omega
    · right; rw [hs]; dsimp [p]; congr 1 <;> omega

lemma S_T_commute (C : Config) : Function.Commute C.S C.T := C.S_T_apply


lemma S_pow_data (C : Config) (n : ℕ) (z : Zero C) :
    ∃ d : ℤ, 0 ≤ d ∧ d ≤ n ∧
      ((C.S ^ n) z).val = (z.val.1 + 2*(n:ℤ), z.val.2+d) := by
  induction n with
  | zero => exact ⟨0, by omega, by omega, by simp⟩
  | succ n ih =>
    obtain ⟨d,hd0,hdn,hp⟩ := ih
    obtain ⟨e,he,hs⟩ := C.S_data ((C.S^n) z)
    refine ⟨d+e, ?_, ?_, ?_⟩
    · rcases he with rfl | rfl <;> omega
    · rcases he with rfl | rfl <;> omega
    · rw [pow_succ', Equiv.Perm.mul_apply, hs, hp]
      simp only [Prod.fst, Prod.snd, Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring

lemma T_pow_data (C : Config) (n : ℕ) (z : Zero C) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ n ∧
      ((C.T ^ n) z).val = (z.val.1+k, z.val.2 + 2*(n:ℤ)) := by
  induction n with
  | zero => exact ⟨0, by omega, by omega, by simp⟩
  | succ n ih =>
    obtain ⟨k,hk0,hkn,hp⟩ := ih
    obtain ⟨e,he,ht⟩ := C.T_data ((C.T^n) z)
    refine ⟨k+e, ?_, ?_, ?_⟩
    · rcases he with rfl | rfl <;> omega
    · rcases he with rfl | rfl <;> omega
    · rw [pow_succ', Equiv.Perm.mul_apply, ht, hp]
      simp only [Prod.fst, Prod.snd, Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring

lemma S_zpow_data (C : Config) (m : ℤ) (z : Zero C) :
    ∃ d : ℤ, min 0 m ≤ d ∧ d ≤ max 0 m ∧
      ((C.S ^ m) z).val = (z.val.1 + 2*m, z.val.2+d) := by
  cases m with
  | ofNat n =>
    obtain ⟨d,hd0,hdn,hp⟩ := C.S_pow_data n z
    exact ⟨d, by simpa using hd0, by simpa using hdn, by simpa using hp⟩
  | negSucc n =>
    let v : Zero C := (C.S ^ (Int.negSucc n)) z
    obtain ⟨d,hd0,hdn,hp⟩ := C.S_pow_data (n+1) v
    have hv : (C.S ^ (n+1)) v = z := by
      dsimp [v]
      simp only [zpow_negSucc, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [hv] at hp
    refine ⟨-d, ?_, ?_, ?_⟩
    · simp only [Int.negSucc_eq, min_eq_right (by omega : (-(n+1:ℤ)) ≤ 0)]
      omega
    · simp only [Int.negSucc_eq, max_eq_left (by omega : (-(n+1:ℤ)) ≤ 0)]
      omega
    · have hx := congrArg Prod.fst hp
      have hy := congrArg Prod.snd hp
      change v.val = _
      apply Prod.ext
      · dsimp only at hx ⊢
        simp only [Int.negSucc_eq]
        omega
      · dsimp only at hy ⊢
        omega

lemma T_zpow_data (C : Config) (m : ℤ) (z : Zero C) :
    ∃ k : ℤ, min 0 m ≤ k ∧ k ≤ max 0 m ∧
      ((C.T ^ m) z).val = (z.val.1+k, z.val.2 + 2*m) := by
  cases m with
  | ofNat n =>
    obtain ⟨k,hk0,hkn,hp⟩ := C.T_pow_data n z
    exact ⟨k, by simpa using hk0, by simpa using hkn, by simpa using hp⟩
  | negSucc n =>
    let v : Zero C := (C.T ^ (Int.negSucc n)) z
    obtain ⟨k,hk0,hkn,hp⟩ := C.T_pow_data (n+1) v
    have hv : (C.T ^ (n+1)) v = z := by
      dsimp [v]
      simp only [zpow_negSucc, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [hv] at hp
    refine ⟨-k, ?_, ?_, ?_⟩
    · simp only [Int.negSucc_eq, min_eq_right (by omega : (-(n+1:ℤ)) ≤ 0)]
      omega
    · simp only [Int.negSucc_eq, max_eq_left (by omega : (-(n+1:ℤ)) ≤ 0)]
      omega
    · have hx := congrArg Prod.fst hp
      have hy := congrArg Prod.snd hp
      change v.val = _
      apply Prod.ext
      · dsimp only at hx ⊢
        omega
      · dsimp only at hy ⊢
        simp only [Int.negSucc_eq]
        omega

#print axioms S_zpow_data
#print axioms T_zpow_data
#print axioms forbidden_forward
#print axioms snake_right_iff
#print axioms S_T_commute
end Config
end MiklosPost.Additive
