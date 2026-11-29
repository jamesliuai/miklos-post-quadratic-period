module

public import GeneralLocal
public import QuadraticPeriod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace MiklosPost.GeneralBounds

/-- A positive-step permutation on residues must wind at least once in a
complete orbit; summing the step bound gives the period/order inequality. -/
theorem positive_step_bound {X : Type*} [Finite X] (p s : ℕ)
    (R : Equiv.Perm X) (val : X → ZMod p) (step : X → ℕ)
    (hstep : ∀ x, val (R x)=val x+(step x : ZMod p))
    (hpos : ∀ x, 0<step x) (hbound : ∀ x, step x≤s) (x₀ : X) :
    p≤orderOf R*s := by
  have hsum : ∀ n : ℕ, val ((R^n) x₀)=val x₀+
      ((∑ i ∈ Finset.range n, step ((R^i) x₀) : ℕ) : ZMod p) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,hstep,ih,Finset.sum_range_succ,Nat.cast_add]
      simp only [add_assoc]
  let S := ∑ i ∈ Finset.range (orderOf R), step ((R^i) x₀)
  have hS : (S : ZMod p)=0 := by
    have hh := hsum (orderOf R)
    rw [pow_orderOf_eq_one] at hh
    simp only [Equiv.Perm.one_apply] at hh
    change val x₀=val x₀+(S:ZMod p) at hh
    exact (add_eq_left.mp hh.symm)
  have hle : orderOf R≤S := by
    calc
      orderOf R = ∑ i ∈ Finset.range (orderOf R), (1:ℕ) := by simp
      _ ≤ S := Finset.sum_le_sum (fun i hi => hpos _)
  have hspos : 0<S := lt_of_lt_of_le (orderOf_pos R) hle
  have hsbound : S≤orderOf R*s := by
    calc
      S ≤ ∑ i ∈ Finset.range (orderOf R), s := Finset.sum_le_sum (fun i hi => hbound _)
      _ = orderOf R*s := by simp
  exact (Nat.le_of_dvd hspos ((ZMod.natCast_eq_zero_iff S p).mp hS)).trans hsbound

open GeneralConnected

/-- Independence of losing points from their translate by the first move. -/
theorem losing_card_bound (p : ℕ) [NeZero p] (C : Config (ZMod p)) [Fintype C.Zero] :
    2*Fintype.card C.Zero≤p := by
  classical
  let f : Bool × C.Zero → ZMod p := fun x => if x.1 then x.2.1+C.a else x.2.1
  have hinj : Function.Injective f := by
    rintro ⟨b,x⟩ ⟨d,y⟩ h
    cases b <;> cases d
    · have he : x=y := Subtype.ext (by simpa [f] using h)
      simp [he]
    · have he : x.1=y.1+C.a := by simpa [f] using h
      exact False.elim ((C.forward y.2).1 (he ▸ x.2))
    · have he : y.1=x.1+C.a := by simpa [f] using h.symm
      exact False.elim ((C.forward x.2).1 (he ▸ y.2))
    · have hh : x.1+C.a=y.1+C.a := by simpa [f] using h
      have he : x=y := Subtype.ext (add_right_cancel hh)
      simp [he]
  have hh := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_prod,Fintype.card_bool,ZMod.card] using hh

lemma zero_nonempty {G : Type*} [AddCommGroup G] (C : Config G) : Nonempty C.Zero := by
  rcases C.cover 0 with h | h | h | h
  · exact ⟨⟨0,h⟩⟩
  · exact ⟨⟨0-C.a,h⟩⟩
  · exact ⟨⟨0-C.b,h⟩⟩
  · exact ⟨⟨0-C.c,h⟩⟩

/-- The a+c snake has strictly positive physical integer steps. -/
theorem V_order_bound (A : Moves) (p : ℕ) [NeZero p] (C : Config (ZMod p))
    (ha : C.a=(A.a:ZMod p)) (hb : C.b=(A.b:ZMod p)) (hc : C.c=(A.c:ZMod p)) :
    p≤orderOf C.V*(A.a+A.c) := by
  classical
  obtain ⟨x₀⟩ := zero_nonempty C
  let step : C.Zero → ℕ := fun x => if C.v x then A.a+A.c else A.a+A.c-A.b
  have haa := A.positive
  have hab := A.ab
  have hbc := A.bc
  have hle : A.b≤A.a+A.c := by omega
  apply positive_step_bound p (A.a+A.c) C.V Subtype.val step ?_ ?_ ?_ x₀
  · intro x
    cases hv : C.v x
    · rw [C.V_back x hv,ha,hb,hc]
      simp [step,hv,Nat.cast_sub hle,Nat.cast_add,add_assoc,add_sub_assoc]
    · rw [C.V_forward x hv,ha,hc]
      simp [step,hv,Nat.cast_add,add_assoc]
  · intro x
    dsimp [step]
    split <;> omega
  · intro x
    dsimp [step]
    split <;> omega

/-- The b+c snake has strictly positive physical integer steps. -/
theorem W_order_bound (A : Moves) (p : ℕ) [NeZero p] (C : Config (ZMod p))
    (ha : C.a=(A.a:ZMod p)) (hb : C.b=(A.b:ZMod p)) (hc : C.c=(A.c:ZMod p)) :
    p≤orderOf C.W*(A.b+A.c) := by
  classical
  obtain ⟨x₀⟩ := zero_nonempty C
  let step : C.Zero → ℕ := fun x => if C.w x then A.b+A.c else A.b+A.c-A.a
  have haa := A.positive
  have hab := A.ab
  have hbc := A.bc
  have hle : A.a≤A.b+A.c := by omega
  apply positive_step_bound p (A.b+A.c) C.W Subtype.val step ?_ ?_ ?_ x₀
  · intro x
    cases hw : C.w x
    · rw [C.W_back x hw,ha,hb,hc]
      simp [step,hw,Nat.cast_sub hle,Nat.cast_add,add_assoc,add_sub_assoc]
    · rw [C.W_forward x hw,hb,hc]
      simp [step,hw,Nat.cast_add,add_assoc]
  · intro x
    dsimp [step]
    split <;> omega
  · intro x
    dsimp [step]
    split <;> omega

lemma cast_nat_ne_zero (p n : ℕ) (hn : 0<n) (hlt : n<p) : (n:ZMod p)≠0 := by
  intro h
  have hv := congrArg ZMod.val h
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hlt,ZMod.val_zero] using
    (show n≠0 from Nat.ne_of_gt hn) (by simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hlt,ZMod.val_zero] using hv)

/-- In the possible-counterexample regime a nonadditive first snake has no
fixed point; the two possible physical displacements cannot vanish modulo p. -/
theorem U_ne_fixed (A : Moves) (p : ℕ) [NeZero p] (C : Config (ZMod p))
    (ha : C.a=(A.a:ZMod p)) (hb : C.b=(A.b:ZMod p)) (hc : C.c=(A.c:ZMod p))
    (hp : A.c^2≤p) (hadd : A.c≠A.a+A.b) (x : C.Zero) : C.U x≠x := by
  intro hfix
  have haa := A.positive
  have hab := A.ab
  have hbc := A.bc
  have hc₃ : 3≤A.c := by omega
  have hlarge : 2*A.c≤p := by nlinarith
  have hspos : 0<A.a+A.b := by omega
  have hsumlt : A.a+A.b<p := by omega
  have hclt : A.c<p := by omega
  have hval := congrArg Subtype.val hfix
  cases hu : C.u x
  · rw [C.U_back x hu,ha,hb,hc] at hval
    have hzero : (A.a:ZMod p)+(A.b:ZMod p)-(A.c:ZMod p)=0 := by
      apply add_eq_left.mp
      simpa only [add_assoc,add_sub_assoc] using hval
    have he : ((A.a+A.b:ℕ):ZMod p)=(A.c:ZMod p) := by
      simpa only [Nat.cast_add] using sub_eq_zero.mp hzero
    have hv := congrArg ZMod.val he
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hsumlt,Nat.mod_eq_of_lt hclt] at hv
    exact hadd hv.symm
  · rw [C.U_forward x hu,ha,hb] at hval
    have hzero : ((A.a+A.b:ℕ):ZMod p)=0 := by
      apply add_eq_left.mp
      simpa only [Nat.cast_add,add_assoc] using hval
    exact cast_nat_ne_zero p (A.a+A.b) hspos hsumlt hzero

/-- The nonadditive snake contributes at least a factor two to the direct product. -/
theorem U_order_ge_two (A : Moves) (p : ℕ) [NeZero p] (C : Config (ZMod p))
    (ha : C.a=(A.a:ZMod p)) (hb : C.b=(A.b:ZMod p)) (hc : C.c=(A.c:ZMod p))
    (hp : A.c^2≤p) (hadd : A.c≠A.a+A.b) : 2≤orderOf C.U := by
  have hpos := orderOf_pos C.U
  by_contra hn
  have he : orderOf C.U=1 := by omega
  have hU : C.U=1 := orderOf_eq_one_iff.mp he
  obtain ⟨x₀⟩ := zero_nonempty C
  exact U_ne_fixed A p C ha hb hc hp hadd x₀ (by rw [hU]; rfl)

#print axioms positive_step_bound
#print axioms losing_card_bound
#print axioms V_order_bound
#print axioms W_order_bound
#print axioms U_ne_fixed
#print axioms U_order_ge_two
end MiklosPost.GeneralBounds
