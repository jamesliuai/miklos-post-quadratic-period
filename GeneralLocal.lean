module

public import GeneralConnected
public import GeneralFinite

@[expose] public section

namespace MiklosPost.GeneralConnected

variable {G : Type*} [AddCommGroup G]

namespace Config

abbrev Zero (C : Config G) := {x : G // C.L x}

noncomputable def short (C : Config G) (x : C.Zero) : Bool := by
  classical
  exact decide (C.L (x.1+C.a+C.b))

noncomputable def snakeFun (C : Config G) (x : C.Zero) : C.Zero := by
  classical
  exact if h : C.L (x.1+C.a+C.b) then ⟨x.1+C.a+C.b,h⟩
    else ⟨x.1+C.a+C.b-C.c, by have hr := C.pair_ab x.2; tauto⟩

lemma short_iff (C : Config G) (x : C.Zero) :
    C.short x = true ↔ C.L (x.1+C.a+C.b) := by
  classical
  simp [short]

lemma snakeFun_forward (C : Config G) (x : C.Zero) (h : C.short x=true) :
    (C.snakeFun x).1=x.1+C.a+C.b := by
  classical
  simp [snakeFun, (C.short_iff x).mp h]

lemma snakeFun_back (C : Config G) (x : C.Zero) (h : C.short x=false) :
    (C.snakeFun x).1=x.1+C.a+C.b-C.c := by
  classical
  have hn : ¬C.L (x.1+C.a+C.b) := by
    intro hh
    have ht := (C.short_iff x).mpr hh
    simp [h] at ht
  simp [snakeFun, hn]

lemma snakeFun_cases (C : Config G) (x : C.Zero) :
    (C.short x=true ∧ (C.snakeFun x).1=x.1+C.a+C.b) ∨
    (C.short x=false ∧ (C.snakeFun x).1=x.1+C.a+C.b-C.c) := by
  cases h : C.short x
  · exact Or.inr ⟨rfl,C.snakeFun_back x h⟩
  · exact Or.inl ⟨rfl,C.snakeFun_forward x h⟩

lemma snakeFun_injective (C : Config G) : Function.Injective C.snakeFun := by
  intro x y h
  have hv := congrArg Subtype.val h
  rcases C.snakeFun_cases x with ⟨hx,ex⟩ | ⟨hx,ex⟩ <;>
    rcases C.snakeFun_cases y with ⟨hy,ey⟩ | ⟨hy,ey⟩
  · apply Subtype.ext
    rw [ex,ey] at hv
    exact add_right_cancel (add_right_cancel hv)
  · exfalso
    have he : y.1=x.1+C.c := by
      rw [ex,ey] at hv
      have hh := (eq_sub_iff_add_eq).mp hv
      symm
      apply add_right_cancel (b := C.a+C.b)
      calc
        x.1+C.c+(C.a+C.b)=x.1+C.a+C.b+C.c := by abel
        _=y.1+C.a+C.b := hh
        _=y.1+(C.a+C.b) := by abel
    exact (C.forward x.2).2.2 (by rw [←he]; exact y.2)
  · exfalso
    have he : x.1=y.1+C.c := by
      rw [ex,ey] at hv
      have hh := (eq_sub_iff_add_eq).mp hv.symm
      symm
      apply add_right_cancel (b := C.a+C.b)
      calc
        y.1+C.c+(C.a+C.b)=y.1+C.a+C.b+C.c := by abel
        _=x.1+C.a+C.b := hh
        _=x.1+(C.a+C.b) := by abel
    exact (C.forward y.2).2.2 (by rw [←he]; exact x.2)
  · apply Subtype.ext
    rw [ex,ey] at hv
    have hh := congrArg (fun z => z+C.c) hv
    simp only [sub_add_cancel] at hh
    exact add_right_cancel (add_right_cancel hh)

noncomputable def U (C : Config G) [Finite G] : Equiv.Perm C.Zero :=
  Equiv.ofBijective C.snakeFun ⟨C.snakeFun_injective,Finite.surjective_of_injective C.snakeFun_injective⟩

noncomputable def V (C : Config G) [Finite G] : Equiv.Perm C.Zero := C.swapBC.U
noncomputable def W (C : Config G) [Finite G] : Equiv.Perm C.Zero := C.rotate.U
noncomputable def u (C : Config G) : C.Zero → Bool := C.short
noncomputable def v (C : Config G) : C.Zero → Bool := C.swapBC.short
noncomputable def w (C : Config G) : C.Zero → Bool := C.rotate.short

lemma U_apply (C : Config G) [Finite G] (x : C.Zero) : C.U x=C.snakeFun x := rfl
lemma V_apply (C : Config G) [Finite G] (x : C.Zero) : C.V x=C.swapBC.snakeFun x := rfl
lemma W_apply (C : Config G) [Finite G] (x : C.Zero) : C.W x=C.rotate.snakeFun x := rfl

lemma U_forward (C : Config G) [Finite G] (x : C.Zero) (h : C.u x=true) :
    (C.U x).1=x.1+C.a+C.b := C.snakeFun_forward x h
lemma U_back (C : Config G) [Finite G] (x : C.Zero) (h : C.u x=false) :
    (C.U x).1=x.1+C.a+C.b-C.c := C.snakeFun_back x h
lemma V_forward (C : Config G) [Finite G] (x : C.Zero) (h : C.v x=true) :
    (C.V x).1=x.1+C.a+C.c := C.swapBC.snakeFun_forward x h
lemma V_back (C : Config G) [Finite G] (x : C.Zero) (h : C.v x=false) :
    (C.V x).1=x.1+C.a+C.c-C.b := C.swapBC.snakeFun_back x h
lemma W_forward (C : Config G) [Finite G] (x : C.Zero) (h : C.w x=true) :
    (C.W x).1=x.1+C.b+C.c := C.rotate.snakeFun_forward x h
lemma W_back (C : Config G) [Finite G] (x : C.Zero) (h : C.w x=false) :
    (C.W x).1=x.1+C.b+C.c-C.a := C.rotate.snakeFun_back x h

lemma u_iff (C : Config G) (x : C.Zero) :
    C.u x=true ↔ C.L (x.1+C.a+C.b) := C.short_iff x
lemma v_iff (C : Config G) (x : C.Zero) :
    C.v x=true ↔ C.L (x.1+C.a+C.c) := C.swapBC.short_iff x
lemma w_iff (C : Config G) (x : C.Zero) :
    C.w x=true ↔ C.L (x.1+C.b+C.c) := C.rotate.short_iff x

lemma uv_tt (C : Config G) [Finite G] (x : C.Zero)
    (hu : C.u x=true) (hv : C.v x=true) :
    C.u (C.V x)=true ∧ C.v (C.U x)=true := by
  have hU := C.U_forward x hu
  have hV := C.V_forward x hv
  have hz : C.L (x.1+C.a+C.a+C.b+C.c) := by
    apply (C.rule _).mpr
    constructor
    · convert (C.forward (C.U x).2).2.2 using 1 <;> rw [hU] <;> congr 1 <;> abel
    constructor
    · convert (C.forward (C.V x).2).1 using 1 <;> rw [hV] <;> congr 1 <;> abel
    · convert (C.forward (C.U x).2).1 using 1 <;> rw [hU] <;> congr 1 <;> abel
  constructor
  · apply (C.u_iff _).mpr
    rw [hV]
    simpa only [add_comm,add_left_comm,add_assoc] using hz
  · apply (C.v_iff _).mpr
    rw [hU]
    simpa only [add_comm,add_left_comm,add_assoc] using hz

lemma uv_ff (C : Config G) [Finite G] (x : C.Zero)
    (hu : C.u x=false) (hv : C.v x=false) :
    C.u (C.V x)=C.v (C.U x) := by
  have hU := C.U_back x hu
  have hV := C.V_back x hv
  have h₁ := C.pair_ab (C.V x).2
  have h₂ := C.pair_ac (C.U x).2
  rw [hV] at h₁
  rw [hU] at h₂
  have e₁ : x.1+C.a+C.c-C.b+C.a+C.b-C.c=x.1+C.a+C.a := by abel
  have e₂ : x.1+C.a+C.b-C.c+C.a+C.c-C.b=x.1+C.a+C.a := by abel
  rw [e₁] at h₁
  rw [e₂] at h₂
  have he : (C.u (C.V x)=true) ↔ (C.v (C.U x)=true) := by
    rw [C.u_iff,C.v_iff,hV,hU]
    exact h₁.trans h₂.symm
  cases h₃ : C.u (C.V x) <;> cases h₄ : C.v (C.U x) <;> simp_all

lemma uv_tf (C : Config G) [Finite G] (x : C.Zero)
    (hu : C.u x=true) (hv : C.v x=false) :
    C.u (C.V x)≠C.v (C.U x) := by
  have hU := C.U_forward x hu
  have hV := C.V_back x hv
  have h₂ := C.pair_ac (C.U x).2
  rw [hU] at h₂
  have e : x.1+C.a+C.b+C.a+C.c-C.b=x.1+C.a+C.c-C.b+C.a+C.b := by abel
  rw [e] at h₂
  have he : (C.v (C.U x)=true) ↔ ¬(C.u (C.V x)=true) := by
    rw [C.u_iff,C.v_iff,hV,hU]
    exact h₂
  cases h₃ : C.u (C.V x) <;> cases h₄ : C.v (C.U x) <;> simp_all

lemma uv_ft (C : Config G) [Finite G] (x : C.Zero)
    (hu : C.u x=false) (hv : C.v x=true) :
    C.u (C.V x)≠C.v (C.U x) := by
  have hU := C.U_back x hu
  have hV := C.V_forward x hv
  have h₁ := C.pair_ab (C.V x).2
  rw [hV] at h₁
  have e : x.1+C.a+C.c+C.a+C.b-C.c=x.1+C.a+C.b-C.c+C.a+C.c := by abel
  rw [e] at h₁
  have he : (C.u (C.V x)=true) ↔ ¬(C.v (C.U x)=true) := by
    rw [C.u_iff,C.v_iff,hV,hU]
    exact h₁
  cases h₃ : C.u (C.V x) <;> cases h₄ : C.v (C.U x) <;> simp_all

lemma uv_balance (C : Config G) [Finite G] (x : C.Zero) :
    GeneralFinite.bit (C.u x)+GeneralFinite.bit (C.v x)=
      GeneralFinite.bit (C.u (C.V x))+GeneralFinite.bit (C.v (C.U x)) := by
  classical
  letI : Fintype C.Zero := Fintype.ofFinite _
  apply GeneralFinite.pair_balance C.U C.V C.u C.v _ x
  intro y
  cases hu : C.u y <;> cases hv : C.v y
  · simp [GeneralFinite.bit]
  · have hh := C.uv_ft y hu hv
    cases h₁ : C.u (C.V y) <;> cases h₂ : C.v (C.U y) <;> simp_all [GeneralFinite.bit]
  · have hh := C.uv_tf y hu hv
    cases h₁ : C.u (C.V y) <;> cases h₂ : C.v (C.U y) <;> simp_all [GeneralFinite.bit]
  · have hh := C.uv_tt y hu hv
    simp [hh.1,hh.2,GeneralFinite.bit]

lemma uv_no_ff (C : Config G) [Finite G] (x : C.Zero)
    (hu : C.u x=false) (hv : C.v x=false) :
    C.u (C.V x)=false ∧ C.v (C.U x)=false := by
  have h := C.uv_balance x
  rw [hu,hv] at h
  cases h₁ : C.u (C.V x) <;> cases h₂ : C.v (C.U x) <;> simp_all [GeneralFinite.bit]

lemma no_both_back (C : Config G) [Finite G] {x : G} (hx : C.L x)
    (hu : C.L (x+C.a+C.b-C.c)) (hv : C.L (x+C.a+C.c-C.b)) :
    C.L (x+C.a+C.a) := by
  let z : C.Zero := ⟨x,hx⟩
  have huf : C.u z=false := by
    cases hh : C.u z
    · rfl
    · exfalso
      exact (C.pair_ab hx).mp ((C.u_iff z).mp hh) hu
  have hvf : C.v z=false := by
    cases hh : C.v z
    · rfl
    · exfalso
      exact (C.pair_ac hx).mp ((C.v_iff z).mp hh) hv
  have h := C.U_back (C.V z) (C.uv_no_ff z huf hvf).1
  rw [C.V_back z hvf] at h
  have e : z.1+C.a+C.c-C.b+C.a+C.b-C.c=x+C.a+C.a := by dsimp [z]; abel
  rw [e] at h
  rw [←h]
  exact (C.U (C.V z)).2

lemma uv_commute_of_flags (C : Config G) [Finite G] (x : C.Zero)
    (hu : C.u (C.V x)=C.u x) (hv : C.v (C.U x)=C.v x) :
    C.U (C.V x)=C.V (C.U x) := by
  apply Subtype.ext
  cases h₁ : C.u x <;> cases h₂ : C.v x
  all_goals rw [h₁] at hu; rw [h₂] at hv
  · rw [C.U_back _ hu,C.V_back _ hv,C.U_back _ h₁,C.V_back _ h₂]
    abel
  · rw [C.U_back _ hu,C.V_forward _ hv,C.U_back _ h₁,C.V_forward _ h₂]
    abel
  · rw [C.U_forward _ hu,C.V_back _ hv,C.U_forward _ h₁,C.V_back _ h₂]
    abel
  · rw [C.U_forward _ hu,C.V_forward _ hv,C.U_forward _ h₁,C.V_forward _ h₂]
    abel

lemma uv_square (C : Config G) [Finite G] (x : C.Zero)
    (hv : C.v x=true) (hu : C.u (C.V x)=C.u x) :
    C.v (C.U x)=true ∧ C.U (C.V x)=C.V (C.U x) := by
  have hb := C.uv_balance x
  rw [hu,hv] at hb
  have hh : C.v (C.U x)=true := by
    cases hc : C.u x <;> cases hd : C.v (C.U x) <;> simp_all [GeneralFinite.bit]
  exact ⟨hh,C.uv_commute_of_flags x hu (hh.trans hv.symm)⟩

/-- Exchange the first two directions. -/
abbrev swapAB (C : Config G) : Config G where
  a := C.b
  b := C.a
  c := C.c
  L := C.L
  rule x := by have h := C.rule x; tauto

@[simp] lemma swapAB_u (C : Config G) : C.swapAB.u=C.u := by
  funext x
  have he : (C.swapAB.u x=true) ↔ (C.u x=true) := by
    rw [C.swapAB.u_iff,C.u_iff]
    change C.L (x.1+C.b+C.a) ↔ C.L (x.1+C.a+C.b)
    have e : x.1+C.b+C.a=x.1+C.a+C.b := by abel
    rw [e]
  cases h₁ : C.swapAB.u x <;> cases h₂ : C.u x <;> simp_all
@[simp] lemma swapAB_v (C : Config G) : C.swapAB.v=C.w := rfl
@[simp] lemma swapAB_U (C : Config G) [Finite G] : C.swapAB.U=C.U := by
  ext x
  cases h : C.u x
  · calc
      (C.swapAB.U x).1=x.1+C.b+C.a-C.c := C.swapAB.U_back x (by simpa using h)
      _=(C.U x).1 := by
        have hh := C.U_back x h
        apply Eq.trans _ hh.symm
        abel
  · calc
      (C.swapAB.U x).1=x.1+C.b+C.a := C.swapAB.U_forward x (by simpa using h)
      _=(C.U x).1 := by
        have hh := C.U_forward x h
        apply Eq.trans _ hh.symm
        abel

@[simp] lemma swapAB_V (C : Config G) [Finite G] : C.swapAB.V=C.W := rfl

@[simp] lemma rotate_rotate_u (C : Config G) : C.rotate.rotate.u=C.v := by
  funext x
  have he : (C.rotate.rotate.u x=true) ↔ (C.v x=true) := by
    rw [C.rotate.rotate.u_iff,C.v_iff]
    change C.L (x.1+C.c+C.a) ↔ C.L (x.1+C.a+C.c)
    have e : x.1+C.c+C.a=x.1+C.a+C.c := by abel
    rw [e]
  cases h₁ : C.rotate.rotate.u x <;> cases h₂ : C.v x <;> simp_all
@[simp] lemma rotate_rotate_v (C : Config G) : C.rotate.rotate.v=C.w := by
  funext x
  have he : (C.rotate.rotate.v x=true) ↔ (C.w x=true) := by
    rw [C.rotate.rotate.v_iff,C.w_iff]
    change C.L (x.1+C.c+C.b) ↔ C.L (x.1+C.b+C.c)
    have e : x.1+C.c+C.b=x.1+C.b+C.c := by abel
    rw [e]
  cases h₁ : C.rotate.rotate.v x <;> cases h₂ : C.w x <;> simp_all
@[simp] lemma rotate_rotate_U (C : Config G) [Finite G] : C.rotate.rotate.U=C.V := by
  ext x
  cases h : C.v x
  · calc
      (C.rotate.rotate.U x).1=x.1+C.c+C.a-C.b := C.rotate.rotate.U_back x (by simpa using h)
      _=(C.V x).1 := by
        have hh := C.V_back x h
        apply Eq.trans _ hh.symm
        abel
  · calc
      (C.rotate.rotate.U x).1=x.1+C.c+C.a := C.rotate.rotate.U_forward x (by simpa using h)
      _=(C.V x).1 := by
        have hh := C.V_forward x h
        apply Eq.trans _ hh.symm
        abel

@[simp] lemma rotate_rotate_V (C : Config G) [Finite G] : C.rotate.rotate.V=C.W := by
  ext x
  cases h : C.w x
  · calc
      (C.rotate.rotate.V x).1=x.1+C.c+C.b-C.a := C.rotate.rotate.V_back x (by simpa using h)
      _=(C.W x).1 := by
        have hh := C.W_back x h
        apply Eq.trans _ hh.symm
        abel
  · calc
      (C.rotate.rotate.V x).1=x.1+C.c+C.b := C.rotate.rotate.V_forward x (by simpa using h)
      _=(C.W x).1 := by
        have hh := C.W_forward x h
        apply Eq.trans _ hh.symm
        abel

lemma uw_tt (C : Config G) [Finite G] (x : C.Zero)
    (hu : C.u x=true) (hw : C.w x=true) :
    C.u (C.W x)=true ∧ C.w (C.U x)=true := by
  simpa only [swapAB_U,swapAB_V,swapAB_u,swapAB_v] using C.swapAB.uv_tt x (by simpa using hu) hw
lemma vw_tt (C : Config G) [Finite G] (x : C.Zero)
    (hv : C.v x=true) (hw : C.w x=true) :
    C.v (C.W x)=true ∧ C.w (C.V x)=true := by
  simpa only [rotate_rotate_U,rotate_rotate_V,rotate_rotate_u,rotate_rotate_v] using
    C.rotate.rotate.uv_tt x (by simpa using hv) (by simpa using hw)
lemma uw_square (C : Config G) [Finite G] (x : C.Zero)
    (hw : C.w x=true) (hu : C.u (C.W x)=C.u x) :
    C.w (C.U x)=true ∧ C.U (C.W x)=C.W (C.U x) := by
  simpa only [swapAB_U,swapAB_V,swapAB_u,swapAB_v] using
    C.swapAB.uv_square x hw (by simpa using hu)
lemma vw_square (C : Config G) [Finite G] (x : C.Zero)
    (hw : C.w x=true) (hv : C.v (C.W x)=C.v x) :
    C.w (C.V x)=true ∧ C.V (C.W x)=C.W (C.V x) := by
  simpa only [rotate_rotate_U,rotate_rotate_V,rotate_rotate_u,rotate_rotate_v] using
    C.rotate.rotate.uv_square x (by simpa using hw) (by simpa using hv)

@[simp] lemma swapBC_u (C : Config G) : C.swapBC.u=C.v := rfl
@[simp] lemma swapBC_v (C : Config G) : C.swapBC.v=C.u := rfl
@[simp] lemma swapBC_U (C : Config G) [Finite G] : C.swapBC.U=C.V := rfl
@[simp] lemma swapBC_V (C : Config G) [Finite G] : C.swapBC.V=C.U := rfl
@[simp] lemma swapBC_w (C : Config G) : C.swapBC.w=C.w := by
  funext x
  have he : (C.swapBC.w x=true) ↔ (C.w x=true) := by
    rw [C.swapBC.w_iff,C.w_iff]
    change C.L (x.1+C.c+C.b) ↔ C.L (x.1+C.b+C.c)
    have e : x.1+C.c+C.b=x.1+C.b+C.c := by abel
    rw [e]
  cases h₁ : C.swapBC.w x <;> cases h₂ : C.w x <;> simp_all
@[simp] lemma swapBC_W (C : Config G) [Finite G] : C.swapBC.W=C.W := by
  ext x
  cases h : C.w x
  · calc
      (C.swapBC.W x).1=x.1+C.c+C.b-C.a := C.swapBC.W_back x (by simpa using h)
      _=(C.W x).1 := by
        have hh := C.W_back x h
        apply Eq.trans _ hh.symm
        abel
  · calc
      (C.swapBC.W x).1=x.1+C.c+C.b := C.swapBC.W_forward x (by simpa using h)
      _=(C.W x).1 := by
        have hh := C.W_forward x h
        apply Eq.trans _ hh.symm
        abel

/-- The oriented bad mixed square: forward/back becomes back/forward. -/
def BadUV (C : Config G) [Finite G] (x : C.Zero) : Prop :=
  C.u x=true ∧ C.v x=false ∧ C.u (C.V x)=false

lemma badUV_vU (C : Config G) [Finite G] {x : C.Zero} (h : C.BadUV x) :
    C.v (C.U x)=true := by
  have hh := C.uv_tf x h.1 h.2.1
  rw [h.2.2] at hh
  cases hd : C.v (C.U x) <;> simp_all

lemma badUV_center (C : Config G) [Finite G] {x : C.Zero} (h : C.BadUV x) :
    C.L (x.1+C.a+C.a) := by
  have he := C.U_back (C.V x) h.2.2
  rw [C.V_back x h.2.1] at he
  have ez : x.1+C.a+C.c-C.b+C.a+C.b-C.c=x.1+C.a+C.a := by abel
  rw [ez] at he
  rw [←he]
  exact (C.U (C.V x)).2

lemma badUV_far (C : Config G) [Finite G] {x : C.Zero} (h : C.BadUV x) :
    C.L (x.1+C.a+C.a+C.b+C.c) := by
  have he := C.V_forward (C.U x) (C.badUV_vU h)
  rw [C.U_forward x h.1] at he
  have ez : x.1+C.a+C.b+C.a+C.c=x.1+C.a+C.a+C.b+C.c := by abel
  rw [ez] at he
  rw [←he]
  exact (C.V (C.U x)).2

lemma badUV_not_double_c (C : Config G) [Finite G] {x : C.Zero} (h : C.BadUV x) :
    ¬C.L (x.1+C.c+C.c) := by
  intro hc
  have hV := C.V_back x h.2.1
  have h₁ : C.rotate.L ((C.V x).1+C.rotate.a+C.rotate.b-C.rotate.c) := by
    dsimp [rotate]
    rw [hV]
    convert hc using 1 <;> abel
  have h₂ : C.rotate.L ((C.V x).1+C.rotate.a+C.rotate.c-C.rotate.b) := by
    dsimp [rotate]
    rw [hV]
    convert C.badUV_center h using 1 <;> abel
  have hz := C.rotate.no_both_back (C.V x).2 h₁ h₂
  have hf := (C.forward (C.U x).2).2.2
  apply hf
  dsimp [rotate] at hz
  rw [hV] at hz
  rw [C.U_forward x h.1]
  convert hz using 1 <;> abel

lemma badUV_w (C : Config G) [Finite G] {x : C.Zero} (h : C.BadUV x) :
    C.w x=true := by
  cases hw : C.w x
  · exfalso
    have h₁ : C.rotate.rotate.L (x.1+C.rotate.rotate.a+C.rotate.rotate.b-C.rotate.rotate.c) := by
      dsimp [rotate]
      have hz := (C.V x).2
      rw [C.V_back x h.2.1] at hz
      convert hz using 1 <;> abel
    have h₂ : C.rotate.rotate.L (x.1+C.rotate.rotate.a+C.rotate.rotate.c-C.rotate.rotate.b) := by
      dsimp [rotate]
      have hz := (C.W x).2
      rw [C.W_back x hw] at hz
      convert hz using 1 <;> abel
    exact C.badUV_not_double_c h (C.rotate.rotate.no_both_back x.2 h₁ h₂)
  · rfl

lemma badUV_wV (C : Config G) [Finite G] {x : C.Zero} (h : C.BadUV x) :
    C.w (C.V x)=true := by
  cases hw : C.w (C.V x)
  · exfalso
    have hz := (C.W (C.V x)).2
    rw [C.W_back _ hw,C.V_back _ h.2.1] at hz
    apply C.badUV_not_double_c h
    convert hz using 1 <;> abel
  · rfl

lemma badUV_wU (C : Config G) [Finite G] {x : C.Zero} (h : C.BadUV x) :
    C.w (C.U x)=true := (C.uw_tt x h.1 (C.badUV_w h)).2

lemma uv_bad_of_center (C : Config G) [Finite G] (x : C.Zero)
    (hu : C.u x=true) (hv : C.v x=false) (hc : C.L (x.1+C.a+C.a)) :
    C.BadUV x := by
  refine ⟨hu,hv,?_⟩
  cases hh : C.u (C.V x)
  · rfl
  · exfalso
    have hz := (C.pair_ab (C.V x).2).mp ((C.u_iff _).mp hh)
    apply hz
    rw [C.V_back _ hv]
    convert hc using 1 <;> abel

lemma badUV_step (C : Config G) [Finite G] {x : C.Zero} (h : C.BadUV x) :
    C.BadUV (C.W x) := by
  have hw := C.badUV_w h
  have hu : C.u (C.W x)=true := (C.uw_tt x h.1 hw).1
  have hv : C.v (C.W x)=false := by
    have hb := C.rotate.rotate.uv_balance x
    simp only [rotate_rotate_U,rotate_rotate_V,rotate_rotate_u,rotate_rotate_v] at hb
    have hwV := C.badUV_wV h
    have hb' : GeneralFinite.bit false+GeneralFinite.bit true=
        GeneralFinite.bit (C.v (C.W x))+GeneralFinite.bit true := by
      exact (congrArg₂ (fun t r => GeneralFinite.bit t+GeneralFinite.bit r) h.2.1 hw).symm.trans
        (hb.trans (congrArg (fun t => GeneralFinite.bit (C.v (C.W x))+GeneralFinite.bit t) hwV))
    clear hb
    cases hh : C.v (C.W x) <;> simp_all [GeneralFinite.bit]
  apply C.uv_bad_of_center (C.W x) hu hv
  rw [C.W_forward _ hw]
  convert C.badUV_far h using 1 <;> abel

lemma badUV_uniform (C : Config G) [Finite G] {x : C.Zero} (h : C.BadUV x) :
    GeneralFinite.UniformOrbit C.W C.w x := by
  have hp : ∀ n : ℕ, C.BadUV ((C.W^n) x) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      simpa only [pow_succ',Equiv.Perm.mul_apply] using C.badUV_step ih
  intro n
  exact C.badUV_w (hp n)

end Config
end MiklosPost.GeneralConnected

#print axioms MiklosPost.GeneralConnected.Config.no_both_back
#print axioms MiklosPost.GeneralConnected.Config.badUV_step
#print axioms MiklosPost.GeneralConnected.Config.badUV_uniform
