import AbcSpanBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c m t x y z l d v r p i k : X}

/-- A span on the scaled sum gives (mc)^l ≤ t^d ≤ m^l r.
    Cancelling the positive power m^l gives the original comparison. -/
theorem abc_span_scale (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ab : IntrinsicSum Q a b c) (nc : ¬ SameRow Q c o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (ht : rc_count Q e o t)
    (ma : am_mul Q e o m a x) (mb : am_mul Q e o m b y) (mc : am_mul Q e o m c z)
    (hl : rc_count Q e o l) (ld : IntrinsicSum Q l e d)
    (span : AbcPowerSpan Q e o x y z d t) (td : rpow_at Q e o t d v)
    (hr : rc_count Q e o r) (ml : rpow_at Q e o m l p)
    (pr : am_mul Q e o p r i) (vi : Within Q e o v i)
    (cl : rpow_at Q e o c l k) : Within Q e o k r := by
  have hp := abc_power_count w hm ml
  have np := abc_power_live w hm nm ml
  have hk := abc_power_count w (count_add w ha hb ab) cl
  obtain ⟨s,_,pk⟩ := cd_mul w hp hk
  have zl := (rpow_product w mc ml cl).mpr pk
  have sv := abc_span_bound w (count_mul w hm ha ma) (count_mul w hm hb mb)
    (ag_distrib w ab ma mb mc) (aq_live w mc nm nc) ht hl ld span zl td
  exact (abc_order w hk hr).resolve_right fun rk =>
    read_no_back w ((abc_dilate w hr hk hp np pr pk).mp rk) (within_trans w sv vi)

#print axioms abc_span_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
