import RHRepeatLabels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


theorem repeat_stage_axis (n : Nat) : ∀ x, UnitStage Q e n x → Aligned Q e x := by
  cases n with
  | zero => exact fun _ h => am_along am_unit h
  | succ n =>
    rintro x ⟨_,_,_,p,ex,_⟩
    exact (p.1.2.2 ex e).mp am_unit

theorem repeat_product (w : rw_marked Q e o f M D P) (loop : Q e e) (n : Nat) :
    ∀ x y z, UnitStage Q e n x → UnitStage Q e n y →
      am_mul Q e o x y z → UnitStage Q e n z := by
  induction n with
  | zero =>
    exact fun _ _ _ ex ey xy =>
      am_congr w (show am_mul Q e o e e e from am_one_left) xy ex ey
  | succ n step =>
    rintro x y z ⟨H,G,a,p,ex,xa,ha⟩ ⟨A,B,b,q,ey,yb,hb⟩ xy
    have xx := am_of (o:=o) p ex xa
    have yy := am_of (o:=o) q ey yb
    obtain ⟨c,ab,_⟩ := am_total w (repeat_stage_axis n a ha) b
    have zz := aq_quad w xx yy xy xy ab
    have old := step a b c ha hb ab
    obtain ⟨U,V,r,ez,zc⟩ := zz.resolve_left
      (fun h => repeat_live loop n c old ((am_is_zero w).mpr h.2))
    exact ⟨U,V,c,am_exact w r,ez,zc,old⟩

theorem repeat_pairing (w : rw_marked Q e o f M D P) (loop : Q e e) (n : Nat)
    (hx : UnitStage Q e n x) (hy : UnitStage Q e n y) :
    ∃ a, UnitStage Q e n a ∧ ap_value Q e o x y a := by
  obtain ⟨z,_,yz,zy,_⟩ := am_star_total w (repeat_stage_axis n y hy)
  obtain ⟨a,xz,_⟩ := am_total w (repeat_stage_axis n x hx) z
  exact ⟨a,repeat_product w loop n x z a hx (repeat_adjoint w loop n y z hy yz) xz,
    hs_pair_product w zy xz⟩

/-- The only nonnegative stage value is the unit. -/
theorem repeat_positive (w : rw_marked Q e o f M D P) (n : Nat) :
    ∀ x, UnitStage Q e n x → ro_real_square Q e o x → SameRow Q e x := by
  induction n with
  | zero => exact fun _ h _ => h
  | succ n step =>
    rintro x ⟨H,G,a,p,ex,xa,old⟩ pos
    have xx := am_of (o:=o) p ex xa
    have ea := step a old (ro_product w pos pos xx)
    have sq := am_move w xx am_refl am_refl (am_rev ea)
    exact (an_order_two w sq).resolve_right
      (fun neg => am_one_live w (ro_proper w (ro_unit w).1 pos neg).1)

/-- A two-face collision would put 3 on a stage by multiplying
    an old value with its negative. That contradicts 3 ≠ 1. -/
theorem repeat_resolve (w : rw_marked Q e o f M D P) (loop : Q e e)
    (n : Nat) (ha : UnitStage Q e n a) (xy : ap_value Q e o x y a)
    (hit : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) :
    ap_value Q e o u v a := by
  have g := an_group w
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨r,three⟩ := g.reversible.toProbeSum.total t e
  obtain ⟨b,uv,_⟩ := ap_total w u v
  rcases hs_match_ambiguity w two three xy uv hit with eq|⟨ab,mul⟩
  · exact ap_compat w uv am_refl am_refl (am_rev eq)
  obtain ⟨d,neg,_⟩ := g.inverse e
  have dd := (an_left w neg).mpr (an_swap w neg)
  obtain ⟨H,G,p,ed,de⟩ := dd.resolve_left (fun z => am_one_live w z.2)
  have one : UnitStage Q e 0 e := am_refl
  have all (m : Nat) : UnitStage Q e m e := by
    induction m with
    | zero => exact one
    | succ m step => exact repeat_keep m e step
  have hd : UnitStage Q e (Nat.succ n) d := ⟨H,G,e,am_exact w p,ed,de,all n⟩
  have lift := repeat_keep n a ha
  have hb := repeat_product w loop _ d a b hd lift ((an_left w neg).mpr ab)
  have hr := repeat_product w loop _ a b r lift hb mul
  have pos := ro_add w (ro_add w (ro_unit w).1 (ro_unit w).1 two) (ro_unit w).1 three
  have er := repeat_positive w _ r hr pos
  have et := an_swap w three
  have ot := g.cancel (g.reversible.toProbeSum.zero g.origin e).2 et er
  exact (ri_two_live w two (am_rev ot)).elim

#print axioms repeat_stage_axis
#print axioms repeat_product
#print axioms repeat_pairing
#print axioms repeat_positive
#print axioms repeat_resolve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
