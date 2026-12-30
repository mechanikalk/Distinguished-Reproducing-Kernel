import OPRootTraceSeed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The second total satisfies p y + 1 = y + p^m.
    This follows by applying the same advance with z=1. -/
theorem op_root_total (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (trace : OPRootTrace Q e o q z p b m x y) :
    ∃ t, rpow_at Q e o p m t ∧ OPRootLine Q e o p e e t y := by
  have one := count_one w
  refine trace (fun i _ y => ∃ t, rpow_at Q e o p i t ∧ OPRootLine Q e o p e e t y) ?_ ?_
  · intro i _ u io _ uo
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have pu := am_move w (am_zero_right w (cd_axis w hp)) am_refl (am_rev uo) am_refl
    exact ⟨e,rpow_null (cd_axis w hp) io am_refl,rc_null uo,o,u,e,pu,am_one_left,
      zero,(ag_rows w uo am_refl am_refl).mpr zero⟩
  rintro i j _ v _ _ _ h y ⟨t,pt,prev⟩ ie _ pv _ _ hv
  have line : OPRootLine Q e o p e e v h := by
    obtain ⟨hh,c,d,k,ph,eh,ce,dt⟩ := prev
    exact ⟨hh,c,d,k,ph,eh,ce,(ag_rows w am_refl (rpow_congr w pt pv am_refl am_refl)
      am_refl).mp dt⟩
  have cv := op_period_power_count w hp pv
  obtain ⟨g,_,pg⟩ := cd_mul w hp cv
  obtain ⟨d,l,ed,dv,hh,c',d',k,pl,el,ce,dg⟩ := op_root_advance w hp one cv line am_one_left pg
  have dh := am_congr w ed am_one_left am_refl am_refl
  have ly := (an_group w).single ((ag_rows w dh am_refl am_refl).mp dv) hv
  exact ⟨g,rpow_succ pv ie pg,count_move w hh ly,c',d',k,
    am_move w pl am_refl ly am_refl,am_move w el am_refl ly am_refl,ce,dg⟩

/-- At a nontrivial return the second total vanishes modulo r. -/
theorem op_root_vanish (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hp : rc_count Q e o p)
    (trace : OPRootTrace Q e o q z p b m x y) (pm : rpow_at Q e o p m t)
    (te : CongruentCount Q e o r t e) (diff : ¬ CongruentCount Q e o r p e) :
    CountDvd Q e o r y := by
  obtain ⟨v,pv,line⟩ := op_root_total w hp trace
  have tv := residue_of_row w hr.1 hr.2.1 (op_period_power_count w hp pm)
    (rpow_congr w pm pv am_refl am_refl)
  exact op_root_line w hr hp (count_one w) line (residue_trans w hr.1 (residue_symm te) tv) diff

#print axioms op_root_total
#print axioms op_root_vanish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
