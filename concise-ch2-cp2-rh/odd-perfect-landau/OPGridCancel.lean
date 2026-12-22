import OPGridTotal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A comparison of powers at the same nonzero exponent
    already compares the bases. If b<a, replace the first
    n−1 factors of b by a and cancel that positive power. -/
theorem op_grid_cancel (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (ax : rpow_at Q e o a n x) (by' : rpow_at Q e o b n y)
    (xy : Within Q e o x y) : Within Q e o a b := by
  rcases op_bound w ha hb with ab|⟨s,hs,ns,bs⟩
  · exact ab
  have na : ¬ SameRow Q a o := fun ao => ns (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w hs) ((ag_rows w am_refl am_refl ao).mp bs)).2
  obtain ⟨k,hk,ke⟩ := (rc_cases hn).resolve_left nn
  obtain ⟨u,_,ak,_⟩ := rpow_total w (cd_axis w ha) hk
  obtain ⟨v,_,bk,_⟩ := rpow_total w (cd_axis w hb) hk
  have hu := op_period_power_count w ha ak
  obtain ⟨z,_,bu⟩ := cd_mul w hb hu
  have vu := op_pow_base w hb bk ak ⟨s,hs,bs⟩
  have yz := op_within_mul w hb vu ((rpow_step w bk ke).mp by') bu
  exact op_limit_cancel w hu (op_pow_live w na ak) ha hb
    (aq_comm w ((rpow_step w ak ke).mp ax) (cd_axis w hu))
    (aq_comm w bu (cd_axis w hu)) (within_trans w xy yz)

#print axioms op_grid_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
