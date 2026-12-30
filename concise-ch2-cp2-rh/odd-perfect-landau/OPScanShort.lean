import OPScanMiss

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

/-- The shorter scan raised to g² falls strictly below g^m.
    The strict step is just g³·h < g⁴·h in the exponent. -/
theorem op_scan_short (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (big : Smaller Q e o e g) (gg : am_mul Q e o g g z) (gq : am_mul Q e o g z q)
    (qt : Smaller Q e o q t) (th : am_mul Q e o t h m)
    (dy : am_mul Q e o d h y) (yy : am_mul Q e o y y k)
    (ke : IntrinsicSum Q k e n) (gv : rpow_at Q e o g g v) (nv : Within Q e o n v)
    (short : OPBatch Q e o d o h s) (sz : rpow_at Q e o s z u)
    (gm : rpow_at Q e o g m r) : Smaller Q e o u r := by
  have hy := count_mul w hd hh dy
  have hn := rc_succ (count_mul w hy hy yy) ke
  have hg := rpow_count gv
  have hz := count_mul w hg hg gg
  obtain ⟨b,_,nb,_⟩ := rpow_total w (cd_axis w hn) hh
  obtain ⟨c,_,vc,_⟩ := rpow_total w (rpow_axis w gv) hh
  obtain ⟨a,_,ca,_⟩ := rpow_total w (rpow_axis w vc) hz
  have sc := within_trans w (op_batch_ceiling w hd hh short dy yy ke nb)
    (op_pow_base w hn nb vc nv)
  have hs := (op_batch_live w hd (rc_null am_refl) short).2.1
  have ua := op_pow_base w hs sz ca sc
  obtain ⟨i,_,gh⟩ := cd_mul w hg hh
  obtain ⟨j,_,zh⟩ := cd_mul w hz hh
  obtain ⟨l,_,gj⟩ := cd_mul w hg (count_mul w hz hh zh)
  have qh := am_compose w gq zh gj
  have iz := am_compose w gh (aq_comm w zh (cd_axis w hh)) gj
  have lm := op_growth_three_scale w hh nh qt
    (aq_comm w qh (cd_axis w hh)) (aq_comm w th (cd_axis w hh))
  have gl := op_iterated_power w (op_iterated_power w gv vc gh) ca iz
  have ar := op_pow_rise w hg big gl gm lm
  exact (op_bound w (op_period_power_count w hg gm) (op_period_power_count w hs sz)).resolve_left
    (fun ru => read_no_back w ar (within_trans w ru ua))

#print axioms op_scan_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
