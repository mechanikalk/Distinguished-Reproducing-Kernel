import OPGridRun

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

/-- A new row contributes twice its length to the exponent.
    The new diagonal position costs at most one further factor. -/
theorem op_grid_step (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (ia : am_mul Q e o i i a) (jb : am_mul Q e o j j b)
    (zi : rpow_at Q e o z i x) (za : rpow_at Q e o z a y)
    (hu : rc_count Q e o u) (ux : Within Q e o u x) (sy : Within Q e o s y)
    (uu : am_mul Q e o u u c) (sc : am_mul Q e o s c t) :
    ∃ v, rpow_at Q e o z b v ∧ Within Q e o t v := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,ig⟩ := plus i i
  obtain ⟨h,ag⟩ := plus a g
  have he := op_grid_step_size w hi ij ia jb ig ag
  have hx := op_period_power_count w hz zi
  obtain ⟨p,hp,xx⟩ := cd_mul w hx hx
  obtain ⟨q,hq,yp⟩ := cd_mul w (op_period_power_count w hz za) hp
  obtain ⟨v,_,zq⟩ := cd_mul w hz hq
  have zh := rpow_add w za (rpow_add w zi zi ig xx) ag yp
  have zv := rpow_succ zh he zq
  have cp := op_mul_limits w hx hu ux ux uu xx
  have tq := op_mul_limits w (op_period_power_count w hz za) (count_mul w hu hu uu) sy cp sc yp
  exact ⟨v,zv,within_trans w tq (divisor_within w hq (op_pow_live w nz zv)
    ⟨z,hz,aq_comm w zq (cd_axis w hq)⟩)⟩

theorem op_grid_lt (w : rw_marked Q e o f M D P) (hi : rc_count Q e o i)
    (hk : rc_count Q e o k) (ij : IntrinsicSum Q i e j) (jk : Within Q e o j k) :
    Smaller Q e o i k :=
  (op_bound w hk hi).resolve_left (fun ki =>
    read_no_back w (show Smaller Q e o i j from ⟨e,count_one w,am_one_live w,ij⟩)
      (within_trans w jk ki))

#print axioms op_grid_step
#print axioms op_grid_lt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
