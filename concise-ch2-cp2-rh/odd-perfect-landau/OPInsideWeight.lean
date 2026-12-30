import OPInsideMiss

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

/-- For i ≥ 2 use the power with two occurrences removed.
    For i = 1 use the unit and a separate nonunit cofactor. -/
theorem op_inside_weight (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (low : Within Q e o h p)
    (nb : ¬ SameRow Q b o) (lower : Within Q e o h b)
    (pow : rpow_at Q e o p j y) (yb : CountDvd Q e o y b)
    (ji : IntrinsicSum Q j e i) (ic : IntrinsicSum Q i e c)
    (hh : rc_count Q e o h) :
    ∃ z u v, rc_count Q e o z ∧ am_mul Q e o t z u ∧ am_mul Q e o h z v ∧
      Within Q e o c u ∧ Within Q e o v b := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  rcases rc_cases (rpow_count pow) with jo|⟨k,hk,kj⟩
  · have ie := (rc_add_zero w jo).mp (an_swap w ji)
    have cd := (an_group w).single ((ag_rows w (am_rev ie) am_refl am_refl).mp ic) two
    exact ⟨e,t,h,count_one w,am_one_right w (cd_axis w ht),am_one_right w (cd_axis w hh),
      ⟨e,count_one w,(ag_rows w cd am_refl am_refl).mpr three⟩,lower⟩
  obtain ⟨z,_,pk,_⟩ := rpow_total w (cd_axis w hp.1) hk
  have hz := op_period_power_count w hp.1 pk
  have jz := op_cell_succ w hp pk kj
  have ez := within_trans w (show Within Q e o e j from ⟨k,hk,an_swap w kj⟩) jz
  obtain ⟨s,_,dz⟩ := cd_mul w hd hz
  obtain ⟨u,_,tz⟩ := cd_mul w ht hz
  obtain ⟨v,_,vz⟩ := cd_mul w hh hz
  have iz := op_limit_add w jz ez ji ((ri_double w two).mp dz)
  have cu := op_limit_add w iz ez ic (ad_right w (an_group w) three dz am_one_left tz)
  have vb := op_target_bound w hz low vz ((rpow_step w pk kj).mp pow)
    (divisor_within w (op_period_power_count w hp.1 pow) nb yb)
  exact ⟨z,u,v,hz,tz,vz,cu,vb⟩

#print axioms op_inside_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
