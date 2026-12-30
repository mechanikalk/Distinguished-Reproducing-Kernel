import OPScaleReading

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


/-- For an odd donor sum the two comparisons give the linear
    bounds j < 2K and, whenever r divides p+1, r ≤ K. -/
theorem op_scale_linear {K J U V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K)
    (kd : am_mul Q e o K d J) (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (dv : am_mul Q e o d v V) :
    Smaller Q e o b V ∧ Smaller Q e o j J ∧ (CountDvd Q e o r q → Within Q e o r K) := by
  have one := count_one w
  have hd := rc_succ one two
  obtain ⟨bv,back⟩ := op_scale_reading w two hr odd pow power ob hp hj pj hv ov div pe qv az dv
  have jJ := op_scale_product w hK kp vk hp hj pj hd dv kd bv
  refine ⟨bv,jJ,?_⟩
  intro rq
  obtain ⟨m,je⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨u,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  exact op_limit_cancel w hd (roc_live w one two) hr.1 hK ((ri_double w two).mpr rr)
    (aq_comm w kd (cd_axis w hd)) (within_trans w (back rq m u je rr) (op_many_succ w jJ je))

#print axioms op_scale_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
