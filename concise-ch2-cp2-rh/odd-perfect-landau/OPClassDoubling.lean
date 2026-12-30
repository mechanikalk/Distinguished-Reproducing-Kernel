import OPClassMultiple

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

/-- At exponent one the base supplies two. Doubling the exponent
    squares the previous power, so one copy supplies the old divisor
    and the other contributes another factor of two. -/
theorem op_class_doubling (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ha : rc_count Q e o a) (da : CountDvd Q e o d a)
    (pow : rpow_at Q e o d k r) (ax : rpow_at Q e o a r x)
    (dr : am_mul Q e o d r v) : CountDvd Q e o v x := by
  have hd := rc_succ (count_one w) two
  refine rpow_induct pow (fun _ r => ∀ x v, rpow_at Q e o a r x →
    am_mul Q e o d r v → CountDvd Q e o v x) ?_ ?_ x v ax dr
  · intro _ r _ re x v ax dr
    have dv := am_congr w (am_one_right w (cd_axis w hd)) dr am_refl (am_rev re)
    exact cd_move w da dv (rpow_congr w (rpow_one w (cd_axis w ha)) ax am_refl (am_rev re))
  intro _ _ i r old ih _ di x v ax dr
  have hi := op_period_power_count w hd old
  obtain ⟨y,_,ay,_⟩ := rpow_total w (cd_axis w ha) hi
  have ry := ih y r ay di
  have dy := cd_trans w (show CountDvd Q e o d r from ⟨i,hi,di⟩) ry
  have yy := (rpow_add_iff w ay ay ((ri_double w two).mp di)).mp ax
  exact op_pair_dvd w (rpow_count ax) (op_period_power_count w ha ay) dy ry dr yy

#print axioms op_class_doubling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
