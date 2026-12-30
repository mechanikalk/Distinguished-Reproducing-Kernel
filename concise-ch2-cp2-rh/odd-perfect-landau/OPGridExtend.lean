import OPGridSquareScan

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

/-- A prefix product divides a longer scan. Apply the
    two-block divisibility law with exactly the missing steps. -/
theorem op_grid_prefix (w : rw_marked Q e o f M D P)
    (first : OPFact Q e o j a) (last : OPFact Q e o k b)
    (jk : Within Q e o j k) : CountDvd Q e o a b := by
  obtain ⟨i,hi,ji⟩ := jk
  obtain ⟨c,fac⟩ := op_fact_exists w hi
  have hc := (op_row_counts w fac).2
  obtain ⟨u,_,ac⟩ := cd_mul w (op_row_counts w first).2 hc
  exact cd_trans w ⟨c,hc,ac⟩ (op_fact_dvd w first fac ji last ac)

/-- A scan at j pays for all the scans from j through 4j if
    each step in the shorter scan was charged four times. -/
theorem op_grid_extend (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hl : am_mul Q e o h l g) (hk : rc_count Q e o k)
    (lj : am_mul Q e o l j x) (kx : Within Q e o k x)
    (gj : am_mul Q e o g j i) (di : rpow_at Q e o d i y)
    (yv : Within Q e o y v) :
    ∃ u p, am_mul Q e o h k u ∧ rpow_at Q e o d u p ∧ Within Q e o p v := by
  have hd := rc_succ (count_one w) two
  obtain ⟨u,hu,hk'⟩ := cd_mul w hh hk
  obtain ⟨r,hr,ur⟩ := op_within_mul w hh kx hk' (op_reassociate w hl lj gj)
  obtain ⟨p,_,du,_⟩ := rpow_total w (cd_axis w hd) hu
  obtain ⟨q,_,dr,_⟩ := rpow_total w (cd_axis w hd) hr
  have py : CountDvd Q e o p y := ⟨q,op_period_power_count w hd dr,(rpow_add_iff w du dr ur).mp di⟩
  exact ⟨u,p,hk',du,within_trans w (divisor_within w (op_period_power_count w hd du)
    (op_pow_live w (roc_live w (count_one w) two) di) py) yv⟩

#print axioms op_grid_prefix
#print axioms op_grid_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
