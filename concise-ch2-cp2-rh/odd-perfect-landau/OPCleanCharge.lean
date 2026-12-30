import OPCleanCost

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

/-- The next whole block after division by m = j(j+1) reaches k.
    Since m is below the successor square and that square is at
    most k, even doubling the block count costs at most four k. -/
theorem op_clean_charge (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : IntrinsicSum Q d d l)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (hk : rc_count Q e o k)
    (jc : IntrinsicSum Q j e c) (cc : am_mul Q e o c c s) (sk : Within Q e o s k)
    (jm : am_mul Q e o j c m) (fk : am_mul Q e o l k z) :
    ∃ B g j' w', rc_count Q e o B ∧ am_mul Q e o m B g ∧ Within Q e o k g ∧
      am_mul Q e o d B j' ∧ am_mul Q e o m j' w' ∧ Within Q e o w' z ∧
      Smaller Q e o m s := by
  have hd := rc_succ (count_one w) two
  have hc := rc_succ hj jc
  have nc := roc_live w hj jc
  have hm := count_mul w hj hc jm
  have mc := ad_right w (an_group w) jc jm am_one_left cc
  have mk := within_trans w (show Within Q e o m s from ⟨c,hc,mc⟩) sk
  obtain ⟨q,r,hq,hr,⟨v,hv,_,rv⟩,x,mq,xr⟩ := residue_exists w hk hm (aq_live w jm nj nc)
  obtain ⟨B,qe⟩ := (an_group w).reversible.toProbeSum.total q e
  have hB := rc_succ hq qe
  obtain ⟨g,_,mB⟩ := cd_mul w hm hB
  have xm := ag_distrib w qe mq (am_one_right w (cd_axis w hm)) mB
  have kg : Within Q e o k g := ⟨v,hv,bezout_translate w rv xr xm⟩
  obtain ⟨a,_,dk⟩ := cd_mul w hd hk
  have ga := op_limit_add w (show Within Q e o x k from ⟨r,hr,xr⟩) mk xm ((ri_double w two).mp dk)
  obtain ⟨j',hj',dB⟩ := cd_mul w hd hB
  obtain ⟨w',_,mj⟩ := cd_mul w hm hj'
  have gg := ag_distrib w ((ri_double w two).mp dB) mB mB mj
  have aa := ad_right w (an_group w) four dk dk fk
  exact ⟨B,g,j',w',hB,mB,kg,dB,mj,op_limit_add w ga ga gg aa,c,hc,nc,mc⟩

#print axioms op_clean_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
