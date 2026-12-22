import OPGridCost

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

/-- At k = 2b, the identity (2^(2h))^b = 2^(hk) fixes the exponent.
    Raise the threshold comparison to b, then cancel the common
    positive power of a from the two products. -/
theorem op_grid_threshold (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b) (hh : rc_count Q e o h)
    (hD : rc_count Q e o a) (nD : ¬ SameRow Q a o)
    (dk : am_mul Q e o d b k) (hu : am_mul Q e o h k u)
    (dh : am_mul Q e o d h i) (powD : rpow_at Q e o d i y)
    (dc : am_mul Q e o a y c) (cb : Within Q e o c b)
    (self : rpow_at Q e o b b x) (Db : rpow_at Q e o a b z)
    (hv : rc_count Q e o v) (vr : am_mul Q e o v z r)
    (bound : Within Q e o x r) (du : rpow_at Q e o d u p) : Within Q e o p v := by
  have hd := rc_succ (count_one w) two
  have hc := count_mul w hD (op_period_power_count w hd powD) dc
  have hz := op_period_power_count w hD Db
  have hp := op_period_power_count w hd du
  have ib := am_compose w (aq_comm w dh (cd_axis w hh)) dk hu
  obtain ⟨t,_,yt,_⟩ := rpow_total w (rpow_axis w powD) hb
  have tp := rpow_congr w (op_iterated_power w powD yt ib) du am_refl am_refl
  have yp := rpow_move w yt am_refl am_refl tp
  obtain ⟨m,_,zp⟩ := cd_mul w hz hp
  have mx := op_pow_base w hc ((rpow_product w dc Db yp).mpr zp) self cb
  exact op_limit_cancel w hz (op_pow_live w nD Db) hp hv zp (aq_comm w vr (cd_axis w hz))
    (within_trans w mx bound)

#print axioms op_grid_threshold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
