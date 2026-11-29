module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace MiklosPost.GeneralConnected

variable {G : Type*} [AddCommGroup G]

/-- NOR on three directions in an arbitrary additive group. -/
structure Config (G : Type*) [AddCommGroup G] where
  a : G
  b : G
  c : G
  L : G → Prop
  rule : ∀ x, L x ↔ ¬L (x-a) ∧ ¬L (x-b) ∧ ¬L (x-c)

namespace Config

lemma forward (C : Config G) {x : G} (h : C.L x) :
    ¬C.L (x+C.a) ∧ ¬C.L (x+C.b) ∧ ¬C.L (x+C.c) := by
  constructor
  · intro hh; exact ((C.rule _).mp hh).1 (by simpa using h)
  constructor
  · intro hh; exact ((C.rule _).mp hh).2.1 (by simpa using h)
  · intro hh; exact ((C.rule _).mp hh).2.2 (by simpa using h)

lemma cover (C : Config G) (x : G) :
    C.L x ∨ C.L (x-C.a) ∨ C.L (x-C.b) ∨ C.L (x-C.c) := by
  have h := C.rule x
  tauto

lemma pair_ab (C : Config G) {x : G} (h : C.L x) :
    C.L (x+C.a+C.b) ↔ ¬C.L (x+C.a+C.b-C.c) := by
  have hf := C.forward h
  have hr := C.rule (x+C.a+C.b)
  have h₁ : x+C.a+C.b-C.a=x+C.b := by abel
  have h₂ : x+C.a+C.b-C.b=x+C.a := by abel
  rw [h₁,h₂] at hr
  tauto

lemma pair_ac (C : Config G) {x : G} (h : C.L x) :
    C.L (x+C.a+C.c) ↔ ¬C.L (x+C.a+C.c-C.b) := by
  have hf := C.forward h
  have hr := C.rule (x+C.a+C.c)
  have h₁ : x+C.a+C.c-C.a=x+C.c := by abel
  have h₃ : x+C.a+C.c-C.c=x+C.a := by abel
  rw [h₁,h₃] at hr
  tauto

lemma pair_bc (C : Config G) {x : G} (h : C.L x) :
    C.L (x+C.b+C.c) ↔ ¬C.L (x+C.b+C.c-C.a) := by
  have hf := C.forward h
  have hr := C.rule (x+C.b+C.c)
  have h₂ : x+C.b+C.c-C.b=x+C.c := by abel
  have h₃ : x+C.b+C.c-C.c=x+C.b := by abel
  rw [h₂,h₃] at hr
  tauto

structure LabelInvariant {α : Type*} (C : Config G) (f : G → α) : Prop where
  ab0 : ∀ {x}, C.L x → C.L (x+C.a+C.b) → f x=f (x+C.a+C.b)
  ab1 : ∀ {x}, C.L x → C.L (x+C.a+C.b-C.c) → f x=f (x+C.a+C.b-C.c)
  ac0 : ∀ {x}, C.L x → C.L (x+C.a+C.c) → f x=f (x+C.a+C.c)
  ac1 : ∀ {x}, C.L x → C.L (x+C.a+C.c-C.b) → f x=f (x+C.a+C.c-C.b)
  bc0 : ∀ {x}, C.L x → C.L (x+C.b+C.c) → f x=f (x+C.b+C.c)
  bc1 : ∀ {x}, C.L x → C.L (x+C.b+C.c-C.a) → f x=f (x+C.b+C.c-C.a)

abbrev rotate (C : Config G) : Config G where
  a := C.b
  b := C.c
  c := C.a
  L := C.L
  rule x := by have h := C.rule x; tauto

abbrev swapBC (C : Config G) : Config G where
  a := C.a
  b := C.c
  c := C.b
  L := C.L
  rule x := by have h := C.rule x; tauto

lemma LabelInvariant.rotate {α : Type*} {C : Config G} {f : G → α}
    (h : C.LabelInvariant f) : C.rotate.LabelInvariant f := by
  constructor
  · exact h.bc0
  · exact h.bc1
  · intro x hx hy
    simpa only [Config.rotate, add_comm, add_left_comm, add_assoc]
      using h.ab0 hx (by simpa only [Config.rotate, add_comm, add_left_comm, add_assoc] using hy)
  · intro x hx hy
    simpa only [Config.rotate, add_comm, add_left_comm, add_assoc]
      using h.ab1 hx (by simpa only [Config.rotate, add_comm, add_left_comm, add_assoc] using hy)
  · intro x hx hy
    simpa only [Config.rotate, add_comm, add_left_comm, add_assoc]
      using h.ac0 hx (by simpa only [Config.rotate, add_comm, add_left_comm, add_assoc] using hy)
  · intro x hx hy
    simpa only [Config.rotate, add_comm, add_left_comm, add_assoc]
      using h.ac1 hx (by simpa only [Config.rotate, add_comm, add_left_comm, add_assoc] using hy)

lemma LabelInvariant.swapBC {α : Type*} {C : Config G} {f : G → α}
    (h : C.LabelInvariant f) : C.swapBC.LabelInvariant f := by
  constructor
  · exact h.ac0
  · exact h.ac1
  · exact h.ab0
  · exact h.ab1
  · intro x hx hy
    simpa only [Config.swapBC, add_comm, add_left_comm, add_assoc]
      using h.bc0 hx (by simpa only [Config.swapBC, add_comm, add_left_comm, add_assoc] using hy)
  · intro x hx hy
    simpa only [Config.swapBC, add_comm, add_left_comm, add_assoc]
      using h.bc1 hx (by simpa only [Config.swapBC, add_comm, add_left_comm, add_assoc] using hy)

lemma merge_ab {α : Type*} (C : Config G) (f : G → α) (hf : C.LabelInvariant f)
    {x : G} (ha : C.L (x-C.a)) (hb : C.L (x-C.b)) : f (x-C.a)=f (x-C.b) := by
  have hn : ¬C.L (x+C.c-C.b) := by
    convert (C.forward hb).2.2 using 1 <;> congr 1 <;> abel
  have hm : C.L (x+C.c) := by
    have h := (C.pair_ac ha).mpr (show ¬C.L (x-C.a+C.a+C.c-C.b) by simpa using hn)
    simpa using h
  have h₁ := hf.ac0 ha (show C.L (x-C.a+C.a+C.c) by simpa using hm)
  have h₂ := hf.bc0 hb (show C.L (x-C.b+C.b+C.c) by simpa using hm)
  simp only [sub_add_cancel] at h₁ h₂
  exact h₁.trans h₂.symm

lemma merge_ac {α : Type*} (C : Config G) (f : G → α) (hf : C.LabelInvariant f)
    {x : G} (ha : C.L (x-C.a)) (hc : C.L (x-C.c)) : f (x-C.a)=f (x-C.c) :=
  C.swapBC.merge_ab f hf.swapBC ha hc

lemma merge_bc {α : Type*} (C : Config G) (f : G → α) (hf : C.LabelInvariant f)
    {x : G} (hb : C.L (x-C.b)) (hc : C.L (x-C.c)) : f (x-C.b)=f (x-C.c) :=
  C.rotate.merge_ab f hf.rotate hb hc

/-- A point and a chosen losing predecessor from its four-point cover. -/
def Covers (C : Config G) (x z : G) : Prop :=
  C.L z ∧ (z=x ∨ z=x-C.a ∨ z=x-C.b ∨ z=x-C.c)

lemma covers_exist (C : Config G) (x : G) : ∃ z, C.Covers x z := by
  rcases C.cover x with h | h | h | h
  · exact ⟨x,h,Or.inl rfl⟩
  · exact ⟨x-C.a,h,Or.inr (Or.inl rfl)⟩
  · exact ⟨x-C.b,h,Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨x-C.c,h,Or.inr (Or.inr (Or.inr rfl))⟩

lemma covering_labels_equal {α : Type*} (C : Config G) (f : G → α)
    (hf : C.LabelInvariant f) {x z t : G}
    (hz : C.Covers x z) (ht : C.Covers x t) : f z=f t := by
  obtain ⟨hz,hzs⟩ := hz
  obtain ⟨ht,hts⟩ := ht
  have hr := C.rule x
  rcases hzs with rfl | rfl | rfl | rfl <;>
    rcases hts with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact C.merge_ab f hf hz ht
    | exact (C.merge_ab f hf ht hz).symm
    | exact C.merge_ac f hf hz ht
    | exact (C.merge_ac f hf ht hz).symm
    | exact C.merge_bc f hf hz ht
    | exact (C.merge_bc f hf ht hz).symm
    | (exfalso; tauto)

noncomputable def coverLabel {α : Type*} (C : Config G) (f : G → α) (x : G) : α :=
  f (Classical.choose (C.covers_exist x))

lemma coverLabel_eq {α : Type*} (C : Config G) (f : G → α)
    (hf : C.LabelInvariant f) {x z : G} (hz : C.Covers x z) :
    C.coverLabel f x=f z :=
  C.covering_labels_equal f hf (Classical.choose_spec (C.covers_exist x)) hz

/-- A covering-label extension; the actual coverLabel supplies one. -/
def Extends {α : Type*} (C : Config G) (f F : G → α) : Prop :=
  ∀ {x z}, C.Covers x z → F x=f z

lemma Extends.rotate {α : Type*} {C : Config G} {f F : G → α}
    (h : C.Extends f F) : C.rotate.Extends f F := by
  intro x z hz
  apply h
  dsimp [Covers, Config.rotate] at hz ⊢
  tauto

lemma Extends.swapBC {α : Type*} {C : Config G} {f F : G → α}
    (h : C.Extends f F) : C.swapBC.Extends f F := by
  intro x z hz
  apply h
  dsimp [Covers, Config.swapBC] at hz ⊢
  tauto

lemma Extends.self {α : Type*} {C : Config G} {f F : G → α}
    (hF : C.Extends f F) {x} (hx : C.L x) : F x=f x :=
  hF ⟨hx,Or.inl rfl⟩

lemma Extends.at_a {α : Type*} {C : Config G} {f F : G → α}
    (hF : C.Extends f F) {x} (hx : C.L x) : F (x+C.a)=f x :=
  hF ⟨hx,Or.inr (Or.inl (by simp))⟩

lemma Extends.at_b {α : Type*} {C : Config G} {f F : G → α}
    (hF : C.Extends f F) {x} (hx : C.L x) : F (x+C.b)=f x :=
  hF ⟨hx,Or.inr (Or.inr (Or.inl (by simp)))⟩

lemma Extends.at_c {α : Type*} {C : Config G} {f F : G → α}
    (hF : C.Extends f F) {x} (hx : C.L x) : F (x+C.c)=f x :=
  hF ⟨hx,Or.inr (Or.inr (Or.inr (by simp)))⟩

lemma mixed_ab {α : Type*} (C : Config G) (f F : G → α)
    (hf : C.LabelInvariant f) (hF : C.Extends f F) {x} (hx : C.L x) :
    F (x+C.a+C.b)=f x := by
  classical
  by_cases h : C.L (x+C.a+C.b)
  · exact (hF.self h).trans (hf.ab0 hx h).symm
  · have h' : C.L (x+C.a+C.b-C.c) := by
      have hh := C.pair_ab hx
      tauto
    exact (hF ⟨h',Or.inr (Or.inr (Or.inr rfl))⟩).trans (hf.ab1 hx h').symm

lemma mixed_ac {α : Type*} (C : Config G) (f F : G → α)
    (hf : C.LabelInvariant f) (hF : C.Extends f F) {x} (hx : C.L x) :
    F (x+C.a+C.c)=f x := C.swapBC.mixed_ab f F hf.swapBC hF.swapBC hx

/-- If the double boundary is losing, it is snake-connected to its source. -/
lemma double_a_zero {α : Type*} (C : Config G) (f : G → α)
    (hf : C.LabelInvariant f) {x} (hx : C.L x) (hr : C.L (x+C.a+C.a)) :
    f (x+C.a+C.a)=f x := by
  classical
  by_cases hb : C.L (x+C.a+C.b-C.c)
  · have h₁ := hf.ab1 hx hb
    have h₂ := hf.ac1 hb (show C.L (x+C.a+C.b-C.c+C.a+C.c-C.b) by
      convert hr using 1 <;> congr 1 <;> abel)
    have he : x+C.a+C.b-C.c+C.a+C.c-C.b=x+C.a+C.a := by abel
    rw [he] at h₂
    exact (h₁.trans h₂).symm
  · have hp := (C.pair_ab hx).mpr hb
    have hfP := C.forward hp
    have hfR := C.forward hr
    have hR : C.L (x+C.a+C.a+C.b+C.c) := by
      apply (C.rule _).mpr
      constructor
      · convert hfP.2.2 using 1 <;> congr 1 <;> abel
      constructor
      · convert hfR.2.2 using 1 <;> congr 1 <;> abel
      · convert hfR.2.1 using 1 <;> congr 1 <;> abel
    have h₁ := hf.ab0 hx hp
    have h₂ := hf.ac0 hp (show C.L (x+C.a+C.b+C.a+C.c) by
      convert hR using 1 <;> congr 1 <;> abel)
    have h₃ := hf.bc0 hr hR
    have he : x+C.a+C.b+C.a+C.c=x+C.a+C.a+C.b+C.c := by abel
    rw [he] at h₂
    exact h₃.trans (h₁.trans h₂).symm

/-- A covering zero of a winning double boundary connects to the source. -/
lemma double_a_cover_b {α : Type*} (C : Config G) (f : G → α)
    (hf : C.LabelInvariant f) {x} (hx : C.L x) (hr : ¬C.L (x+C.a+C.a))
    (hq : C.L (x+C.a+C.a-C.b)) : f (x+C.a+C.a-C.b)=f x := by
  classical
  by_cases hp : C.L (x+C.a+C.c)
  · have h₁ := hf.ac0 hx hp
    have h₂ := hf.bc1 hq (show C.L (x+C.a+C.a-C.b+C.b+C.c-C.a) by
      convert hp using 1 <;> congr 1 <;> abel)
    have he : x+C.a+C.a-C.b+C.b+C.c-C.a=x+C.a+C.c := by abel
    rw [he] at h₂
    exact h₂.trans h₁.symm
  · have hb : C.L (x+C.a+C.c-C.b) := by
      have hh := C.pair_ac hx
      tauto
    have hR : C.L (x+C.a+C.a+C.c) := by
      have hh := (C.pair_ab hb).mpr (show ¬C.L (x+C.a+C.c-C.b+C.a+C.b-C.c) by
        convert hr using 1 <;> congr 1 <;> abel)
      have he : x+C.a+C.c-C.b+C.a+C.b=x+C.a+C.a+C.c := by abel
      rw [he] at hh
      exact hh
    have h₁ := hf.ac1 hx hb
    have h₂ := hf.ab0 hb (show C.L (x+C.a+C.c-C.b+C.a+C.b) by
      have he : x+C.a+C.c-C.b+C.a+C.b=x+C.a+C.a+C.c := by abel
      rw [he]
      exact hR)
    have h₃ := hf.bc0 hq (show C.L (x+C.a+C.a-C.b+C.b+C.c) by
      convert hR using 1 <;> congr 1 <;> abel)
    have he₂ : x+C.a+C.c-C.b+C.a+C.b=x+C.a+C.a+C.c := by abel
    have he₃ : x+C.a+C.a-C.b+C.b+C.c=x+C.a+C.a+C.c := by abel
    rw [he₂] at h₂
    rw [he₃] at h₃
    exact h₃.trans (h₁.trans h₂).symm

lemma double_a {α : Type*} (C : Config G) (f F : G → α)
    (hf : C.LabelInvariant f) (hF : C.Extends f F) {x} (hx : C.L x) :
    F (x+C.a+C.a)=f x := by
  classical
  by_cases hr : C.L (x+C.a+C.a)
  · exact (hF.self hr).trans (C.double_a_zero f hf hx hr)
  · have ha : ¬C.L (x+C.a+C.a-C.a) := by simpa using (C.forward hx).1
    have hc := C.cover (x+C.a+C.a)
    simp only [hr,ha,false_or] at hc
    rcases hc with hb | hc
    · exact (hF ⟨hb,Or.inr (Or.inr (Or.inl rfl))⟩).trans
        (C.double_a_cover_b f hf hx hr hb)
    · exact (hF ⟨hc,Or.inr (Or.inr (Or.inr rfl))⟩).trans
        (C.swapBC.double_a_cover_b f hf.swapBC hx hr hc)

/-- Cover labels are invariant under a unit step in the first direction. -/
lemma extension_step_a {α : Type*} (C : Config G) (f F : G → α)
    (hf : C.LabelInvariant f) (hF : C.Extends f F) (x : G) : F (x+C.a)=F x := by
  rcases C.cover x with hx | ha | hb | hc
  · exact (hF.at_a hx).trans (hF.self hx).symm
  · have h₀ : F x=f (x-C.a) := by simpa using hF.at_a ha
    have h₁ : F (x+C.a)=f (x-C.a) := by simpa using C.double_a f F hf hF ha
    exact h₁.trans h₀.symm
  · have h₀ : F x=f (x-C.b) := by simpa using hF.at_b hb
    have h₁ : F (x+C.a)=f (x-C.b) := by
      convert C.mixed_ab f F hf hF hb using 1 <;> congr 1 <;> abel
    exact h₁.trans h₀.symm
  · have h₀ : F x=f (x-C.c) := by simpa using hF.at_c hc
    have h₁ : F (x+C.a)=f (x-C.c) := by
      convert C.mixed_ac f F hf hF hc using 1 <;> congr 1 <;> abel
    exact h₁.trans h₀.symm

/-- The full local three-dimensional connectivity result: every zero label
invariant along the three snakes extends to a label periodic in all directions. -/
theorem extension_steps {α : Type*} (C : Config G) (f F : G → α)
    (hf : C.LabelInvariant f) (hF : C.Extends f F) (x : G) :
    F (x+C.a)=F x ∧ F (x+C.b)=F x ∧ F (x+C.c)=F x := by
  exact ⟨C.extension_step_a f F hf hF x,
    C.rotate.extension_step_a f F hf.rotate hF.rotate x,
    C.rotate.rotate.extension_step_a f F hf.rotate.rotate (Extends.rotate (Extends.rotate hF)) x⟩

/-- Generation by the three directions turns local covering connectivity into
constancy of every snake-invariant zero label. This applies both to the full
cubic lattice and directly to finite cyclic quotients. -/
theorem invariant_label_constant {α : Type*} (C : Config G) (f : G → α)
    (hf : C.LabelInvariant f)
    (hgen : ∀ q : G, ∃ r s t : ℤ, q=r • C.a+s • C.b+t • C.c)
    {x y : G} (hx : C.L x) (hy : C.L y) : f x=f y := by
  let F := C.coverLabel f
  have hF : C.Extends f F := fun h => C.coverLabel_eq f hf h
  have ha : Function.Periodic F C.a := fun q => (C.extension_steps f F hf hF q).1
  have hb : Function.Periodic F C.b := fun q => (C.extension_steps f F hf hF q).2.1
  have hc : Function.Periodic F C.c := fun q => (C.extension_steps f F hf hF q).2.2
  obtain ⟨r,s,t,hq⟩ := hgen (y-x)
  have hp := ((ha.zsmul r).add_period (hb.zsmul s)).add_period (hc.zsmul t)
  have he := hp x
  rw [← hq] at he
  have hcoord : x+(y-x)=y := by abel
  rw [hcoord] at he
  exact (hF.self hx).symm.trans (he.symm.trans (hF.self hy))

#print axioms extension_steps
#print axioms invariant_label_constant
end Config

/-- Bézout for the exact whole-set coprimality hypothesis, not pairwise gcd. -/
lemma nat_gcd_three_projection_surjective (a b c : ℕ)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) (n : ℤ) :
    ∃ r s t : ℤ, (a:ℤ)*r+(b:ℤ)*s+(c:ℤ)*t=n := by
  have h₁ := Nat.gcd_eq_gcd_ab a b
  have h₂ := Nat.gcd_eq_gcd_ab (Nat.gcd a b) c
  rw [hg] at h₂
  refine ⟨n * Nat.gcdA (Nat.gcd a b) c * Nat.gcdA a b,
    n * Nat.gcdA (Nat.gcd a b) c * Nat.gcdB a b,
    n * Nat.gcdB (Nat.gcd a b) c, ?_⟩
  calc
    _ = n * ((Nat.gcd a b:ℤ)*Nat.gcdA (Nat.gcd a b) c+
      (c:ℤ)*Nat.gcdB (Nat.gcd a b) c) := by rw [h₁]; ring
    _ = n := by rw [← h₂]; simp

#print axioms nat_gcd_three_projection_surjective
/-- The original whole-set gcd hypothesis generates every finite cyclic group. -/
lemma zmod_generation (a b c p : ℕ) (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (q : ZMod p) : ∃ r s t : ℤ,
      q=r • (a : ZMod p)+s • (b : ZMod p)+t • (c : ZMod p) := by
  obtain ⟨n,hn⟩ := (ZMod.intCast_surjective :
    Function.Surjective (fun n : ℤ => (n : ZMod p))) q
  obtain ⟨r,s,t,he⟩ := nat_gcd_three_projection_surjective a b c hg n
  refine ⟨r,s,t,?_⟩
  have hc := congrArg (fun k : ℤ => (k : ZMod p)) he
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hc
  rw [hn] at hc
  simpa only [zsmul_eq_mul, mul_comm] using hc.symm

#print axioms zmod_generation
end MiklosPost.GeneralConnected
