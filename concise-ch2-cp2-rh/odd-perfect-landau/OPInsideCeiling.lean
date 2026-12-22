import OPInsideFull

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

/-- A prime of any even-input return is at least five.
    At positive side m its m-th power already covers 5m. -/
theorem op_inside_ceiling (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mm : am_mul Q e o m m l)
    (hh : rc_count Q e o h) (gl : am_mul Q e o h l g)
    (hr : CountPrime Q e o r) (low : Within Q e o h r)
    (pow : rpow_at Q e o r m v) (vv : am_mul Q e o v v u) : Within Q e o g u := by
  obtain ⟨i,hi,im⟩ := (rc_cases hm).resolve_left nm
  obtain ⟨z,_,ri,_⟩ := rpow_total w (cd_axis w hr.1) hi
  have mz := op_cell_succ w hr ri im
  have rv := (rpow_step w ri im).mp pow
  obtain ⟨a,ha,ar⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have er : Within Q e o e r := ⟨a,ha,an_swap w ar⟩
  have mv := op_mul_limits w hr.1 hm er mz am_one_left rv
  obtain ⟨b,_,hb⟩ := cd_mul w hh hm
  have bv := op_mul_limits w hr.1 hm low mz hb rv
  exact op_mul_limits w (op_period_power_count w hr.1 pow) hm bv mv
    (am_compose w hb mm gl) vv

#print axioms op_inside_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
