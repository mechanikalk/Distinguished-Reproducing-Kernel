import OPFifthSigns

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


/-- Multiply 1+(a+a²)(a²+1) by a−1. Two consecutive
    differences of squares leave precisely a⁵−1. -/
theorem op_fifth_turn {F H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e a)
    (block : OPFifthBlock Q e o a H) (gh : am_mul Q e o g H u)
    (pow : rpow_at Q e o a F z) : IntrinsicSum Q u e z := by
  obtain ⟨c,i,r,k,aa,ac,ce,ir,ke⟩ := block
  have ha := rc_succ hg ge
  have hc := count_mul w ha ha aa
  have hi := count_add w ha hc ac
  have hr := rc_succ hc ce
  have hk := count_mul w hi hr ir
  obtain ⟨s,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have hs := rc_succ ha ae
  obtain ⟨v,hv,gs⟩ := cd_mul w hg hs
  have ve := an_swap w (op_gap_difference w (count_one w) hg ha (an_swap w ge) ae
    am_one_left gs aa)
  obtain ⟨b,hb,vr⟩ := cd_mul w hv hr
  obtain ⟨n,_,cc⟩ := cd_mul w hc hc
  have be := an_swap w (op_gap_difference w (count_one w) hv hc (an_swap w ve) ce
    am_one_left vr cc)
  obtain ⟨m,_,am⟩ := cd_mul w ha hs
  have ai := am_move w am am_refl am_refl ((an_group w).single
    (ag_distrib w ae aa (am_one_right w (cd_axis w ha)) am) (an_swap w ac))
  obtain ⟨l',_,ab⟩ := cd_mul w ha hb
  have sg := aq_comm w gs (cd_axis w hs)
  have sr := aq_comm w vr (cd_axis w hr)
  obtain ⟨p,_,sp⟩ := cd_mul w hs hr
  have pg := am_compose w (aq_comm w sp (cd_axis w hr)) sg sr
  have ap := op_reassociate w ai sp ir
  have gk := aq_comm w (am_compose w ap pg ab) (cd_axis w hg)
  have leg := ag_distrib w ke gk (am_one_right w (cd_axis w hg)) gh
  have pa := rpow_one w (cd_axis w ha)
  have pa2 := rpow_succ pa two aa
  have pa4 := op_iterated_power w pa2
    (rpow_succ (rpow_one w (cd_axis w hc)) two cc) (op_four w two three four)
  have an' := (rpow_step w pa4 five).mp pow
  exact bezout_translate w ge leg (ag_distrib w be ab (am_one_right w (cd_axis w ha)) an')

#print axioms op_fifth_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
