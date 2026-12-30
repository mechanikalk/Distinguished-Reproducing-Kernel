import AbcSliceLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c q l d y z u v : X}

/-- Raising c ≤ qa to d = l + 1 gives c c^l ≤ q^d a^d ≤ c a^d.
    The common factor c is positive. -/
theorem abc_span_power (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hq : rc_count Q e o q) (hl : rc_count Q e o l) (ld : IntrinsicSum Q l e d)
    (qy : rpow_at Q e o q d y) (yc : Within Q e o y c)
    (qa : am_mul Q e o q a z) (cz : Within Q e o c z)
    (cl : rpow_at Q e o c l u) (ad : rpow_at Q e o a d v) :
    Within Q e o u v := by
  have hu := abc_power_count w hc cl
  have hv := abc_power_count w ha ad
  have hy := abc_power_count w hq qy
  obtain ⟨s,cd',_⟩ := abc_power w hc nc (rc_succ hl ld)
  obtain ⟨t,_,yv⟩ := cd_mul w hy hv
  obtain ⟨r,_,cv⟩ := cd_mul w hc hv
  have cu := (rpow_step w cl ld).mp cd'
  have st := abc_power_mono w hc (count_mul w hq ha qa) cz cd' ((rpow_product w qa qy ad).mpr yv)
  have tr := abc_mul_mono w hy hv yc (abc_within_self w v) yv cv
  exact (abc_order w hu hv).resolve_right fun vu =>
    read_no_back w ((abc_dilate w hv hu hc nc cv cu).mp vu) (within_trans w st tr)

#print axioms abc_span_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
