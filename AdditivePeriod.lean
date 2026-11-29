module

public import AdditiveConnected
public import AdditiveAlgebra

@[expose] public section

namespace MiklosPost.Additive
namespace Config

lemma S_T_commute_perm (C : Config) : Commute C.S C.T := by
  apply Equiv.ext
  exact C.S_T_apply

noncomputable def snakeAct (C : Config) (g : ℤ × ℤ) : Equiv.Perm (Zero C) :=
  C.S ^ g.1 * C.T ^ g.2

lemma snakeAct_add (C : Config) (g h : ℤ × ℤ) :
    C.snakeAct (g+h) = C.snakeAct g * C.snakeAct h := by
  simp only [snakeAct, Prod.fst_add, Prod.snd_add, zpow_add]
  have hc := (C.S_T_commute_perm.zpow_zpow h.1 g.2).eq
  calc
    (C.S^g.1*C.S^h.1)*(C.T^g.2*C.T^h.2) =
        C.S^g.1*(C.S^h.1*C.T^g.2)*C.T^h.2 := by group
    _ = C.S^g.1*(C.T^g.2*C.S^h.1)*C.T^h.2 := by rw [hc]
    _ = (C.S^g.1*C.T^g.2)*(C.S^h.1*C.T^h.2) := by group

lemma snakeAct_add_apply (C : Config) (g h : ℤ × ℤ) (z : Zero C) :
    C.snakeAct (g+h) z = C.snakeAct g (C.snakeAct h z) := by
  rw [C.snakeAct_add]
  rfl

/-- The actual deck translation on the lifted zero set. -/
def deck (C : Config) (a b : ℤ)
    (hd : ∀ x y, C.L (x+b) (y-a) ↔ C.L x y) : Equiv.Perm (Zero C) where
  toFun z := ⟨(z.val.1+b,z.val.2-a),(hd _ _).mpr z.property⟩
  invFun z := ⟨(z.val.1-b,z.val.2+a),by
    apply (hd _ _).mp
    simpa using z.property⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp

@[simp] lemma deck_val (C : Config) (a b : ℤ) (hd) (z : Zero C) :
    (C.deck a b hd z).val = (z.val.1+b,z.val.2-a) := rfl

lemma deck_commute_S (C : Config) (a b : ℤ) (hd) :
    Commute (C.deck a b hd) C.S := by
  apply Equiv.ext
  intro z
  apply Subtype.ext
  symm
  apply C.S_target (C.deck a b hd z) (C.deck a b hd (C.S z)).val
    (C.deck a b hd (C.S z)).property
  rcases C.S_step z with hs | hs
  · left
    simp only [deck_val, hs]
    apply Prod.ext <;> simp <;> omega
  · right
    simp only [deck_val, hs]
    apply Prod.ext <;> simp <;> omega

lemma deck_commute_T (C : Config) (a b : ℤ) (hd) :
    Commute (C.deck a b hd) C.T := by
  apply Equiv.ext
  intro z
  apply Subtype.ext
  symm
  apply C.T_target (C.deck a b hd z) (C.deck a b hd (C.T z)).val
    (C.deck a b hd (C.T z)).property
  rcases C.T_step z with hs | hs
  · left
    simp only [deck_val, hs]
    apply Prod.ext <;> simp <;> omega
  · right
    simp only [deck_val, hs]
    apply Prod.ext <;> simp <;> omega

lemma deck_commute_action (C : Config) (a b : ℤ) (hd) (g : ℤ × ℤ) :
    Commute (C.deck a b hd) (C.snakeAct g) := by
  exact ((C.deck_commute_S a b hd).zpow_right g.1).mul_right
    ((C.deck_commute_T a b hd).zpow_right g.2)

lemma signed_deck_exponents (a b m n d k : ℤ)
    (ha : 0 < a) (hb : 0 < b)
    (hd₁ : min 0 m ≤ d) (hd₂ : d ≤ max 0 m)
    (hk₁ : min 0 n ≤ k) (hk₂ : k ≤ max 0 n)
    (hx : 2*m+k=b) (hy : d+2*n = -a) : 0 < m ∧ n < 0 := by
  by_cases hm : 0 ≤ m <;> by_cases hn : 0 ≤ n
  · simp only [min_eq_left hm, max_eq_right hm,
      min_eq_left hn, max_eq_right hn] at *
    omega
  · have hn' : n ≤ 0 := by omega
    simp only [min_eq_left hm, max_eq_right hm,
      min_eq_right hn', max_eq_left hn'] at *
    omega
  · have hm' : m ≤ 0 := by omega
    simp only [min_eq_right hm', max_eq_left hm',
      min_eq_left hn, max_eq_right hn] at *
    omega
  · have hm' : m ≤ 0 := by omega
    have hn' : n ≤ 0 := by omega
    simp only [min_eq_right hm', max_eq_left hm',
      min_eq_right hn', max_eq_left hn'] at *
    omega

lemma zero_nonempty (C : Config) : Nonempty (Zero C) := by
  rcases C.cover 0 0 with h | h | h | h
  · exact ⟨⟨(0,0),h⟩⟩
  · exact ⟨⟨(-1,0),by simpa using h⟩⟩
  · exact ⟨⟨(0,-1),by simpa using h⟩⟩
  · exact ⟨⟨(-1,-1),by simpa using h⟩⟩

/-- A bijection of zero sites acting as one fixed vector makes that vector
an actual period of the entire losing set. -/
lemma perm_translation_iff (C : Config) (P : Equiv.Perm (Zero C)) (u v : ℤ)
    (hP : ∀ z, (P z).val = (z.val.1+u,z.val.2+v)) :
    ∀ x y, C.L (x+u) (y+v) ↔ C.L x y := by
  intro x y
  constructor
  · intro h
    let q : Zero C := ⟨(x+u,y+v),h⟩
    let z := P.symm q
    have hz := hP z
    have hp : P z = q := P.apply_symm_apply q
    rw [hp] at hz
    have hx := congrArg Prod.fst hz
    have hy := congrArg Prod.snd hz
    dsimp [q] at hx hy
    have hval : z.val = (x,y) := by
      apply Prod.ext <;> simp only <;> omega
    simpa only [hval] using z.property
  · intro h
    let z : Zero C := ⟨(x,y),h⟩
    have hh := (P z).property
    rw [hP] at hh
    exact hh

/-- The complete geometric period bound for an additive lattice lift.
The only extra hypothesis is its actual deck invariance. -/
theorem exists_bounded_translation (C : Config) (a b : ℤ)
    (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ x y, C.L (x+b) (y-a) ↔ C.L x y) :
    ∃ u v : ℤ, (∀ x y, C.L (x+u) (y+v) ↔ C.L x y) ∧
      0 < a*u+b*v ∧ 3*(a*u+b*v) ≤ (a+2*b)*(2*a+b) ∧
      4*(a*u+b*v) ≤ 3*(a+b)^2 ∧ a*u+b*v < (a+b)^2 := by
  classical
  obtain ⟨z₀⟩ := C.zero_nonempty
  have htrans : ∀ z : Zero C, ∃ g : ℤ × ℤ, C.snakeAct g z₀ = z := by
    intro z
    obtain ⟨m,n,hmn⟩ := C.snake_transitive z₀ z
    exact ⟨(m,n),by simpa only [snakeAct, Equiv.Perm.mul_apply] using hmn⟩
  have hcomm : ∀ g z, C.deck a b hd (C.snakeAct g z) =
      C.snakeAct g (C.deck a b hd z) := by
    intro g z
    exact congrArg (fun P : Equiv.Perm (Zero C) => P z)
      (C.deck_commute_action a b hd g).eq
  obtain ⟨g,hg⟩ := MiklosPost.AdditiveAlgebra.commuting_map_is_action
    (fun g z => C.snakeAct g z) C.snakeAct_add_apply z₀ htrans
    (C.deck a b hd) hcomm
  have hglobal : ∀ z, C.deck a b hd z = (C.S^g.1) ((C.T^g.2) z) := by
    simpa only [snakeAct, Equiv.Perm.mul_apply] using hg
  obtain ⟨k₀,hk₀l,hk₀u,hT₀⟩ := C.T_zpow_data g.2 z₀
  obtain ⟨d₀,hd₀l,hd₀u,hS₀⟩ := C.S_zpow_data g.1 ((C.T^g.2) z₀)
  rw [hT₀] at hS₀
  have hxy := congrArg Subtype.val (hglobal z₀)
  rw [deck_val, hS₀] at hxy
  have hx : 2*g.1+k₀=b := by
    have h := congrArg Prod.fst hxy
    dsimp at h
    omega
  have hy : d₀+2*g.2 = -a := by
    have h := congrArg Prod.snd hxy
    dsimp at h
    omega
  obtain ⟨hβ,hneg⟩ := signed_deck_exponents a b g.1 g.2 d₀ k₀
    ha hb hd₀l hd₀u hk₀l hk₀u hx hy
  let β := g.1
  let α := -g.2
  have hβnonneg : 0 ≤ β := by dsimp [β]; omega
  have hα : 0 < α := by dsimp [α]; omega
  have hrel : ∀ z, (C.S^β) z = C.deck a b hd ((C.T^α) z) := by
    intro z
    have h := hglobal ((C.T^α) z)
    dsimp [α] at h
    rw [zpow_neg] at h
    simpa only [β, α, zpow_neg, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h.symm
  have hSx : ∀ z, ((C.S^β) z).val.1 = z.val.1 + 2*β := by
    intro z
    obtain ⟨d,_,_,hh⟩ := C.S_zpow_data β z
    exact congrArg Prod.fst hh
  have hTy : ∀ z, ((C.T^α) z).val.2 = z.val.2 + 2*α := by
    intro z
    obtain ⟨k,_,_,hh⟩ := C.T_zpow_data α z
    exact congrArg Prod.snd hh
  obtain ⟨hSy,hTx⟩ := MiklosPost.AdditiveAlgebra.deck_forces_fixed_displacements
    (fun z : Zero C => z.val.1) (fun z : Zero C => z.val.2)
    (fun z => (C.S^β) z) (fun z => (C.T^α) z) (C.deck a b hd) a b β α hSx hTy
    (fun _ => rfl) (fun _ => rfl) hrel
  let d := 2*α-a
  let k := 2*β-b
  have hdnonneg : 0 ≤ d ∧ d ≤ β := by
    obtain ⟨d',hl,hu,hh⟩ := C.S_zpow_data β z₀
    have hc := hSy z₀
    rw [hh] at hc
    dsimp at hc
    have hd' : d' = d := by dsimp [d]; omega
    subst d'
    simpa only [min_eq_left hβnonneg, max_eq_right hβnonneg] using And.intro hl hu
  have hknonneg : 0 ≤ k ∧ k ≤ α := by
    obtain ⟨k',hl,hu,hh⟩ := C.T_zpow_data α z₀
    have hc := hTx z₀
    rw [hh] at hc
    dsimp at hc
    have hk' : k' = k := by dsimp [k]; omega
    subst k'
    simpa only [min_eq_left (le_of_lt hα), max_eq_right (le_of_lt hα)] using And.intro hl hu
  have hbound := MiklosPost.AdditiveAlgebra.additive_numeric_bound
    a b (β-d) d k (α-k) β α ha hb (by omega) hdnonneg.1
    hknonneg.1 (by omega) (by omega) (by omega)
    (by dsimp [k]; omega) (by dsimp [d]; omega)
  have hcoords : ∀ z, ((C.S^β) z).val = (z.val.1+2*β,z.val.2+d) := by
    intro z
    exact Prod.ext (hSx z) (hSy z)
  refine ⟨2*β,d,C.perm_translation_iff (C.S^β) (2*β) d hcoords,?_,?_,?_,?_⟩
  · dsimp only at hbound
    nlinarith [hbound.1]
  · dsimp only at hbound
    nlinarith [hbound.2.1]
  · dsimp only at hbound
    nlinarith [hbound.2.1,hbound.2.2.1]
  · dsimp only at hbound
    nlinarith [hbound.2.2.2]

theorem exists_short_translation (C : Config) (a b : ℤ)
    (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ x y, C.L (x+b) (y-a) ↔ C.L x y) :
    ∃ u v : ℤ, (∀ x y, C.L (x+u) (y+v) ↔ C.L x y) ∧
      0 < a*u+b*v ∧ a*u+b*v < (a+b)^2 := by
  obtain ⟨u,v,hper,hpos,_,_,hstrict⟩ := C.exists_bounded_translation a b ha hb hd
  exact ⟨u,v,hper,hpos,hstrict⟩

#print axioms exists_bounded_translation
#print axioms exists_short_translation

end Config
end MiklosPost.Additive
