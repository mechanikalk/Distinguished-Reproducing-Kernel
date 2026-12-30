import OPScanShort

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

/-- The same prime occurs on the dilated scan and is absent
    from the scan of all even inputs through 2h. -/
theorem op_scan_fresh (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dg : Smaller Q e o d g)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (hm : rc_count Q e o m)
    (da : am_mul Q e o d g a) (gg : am_mul Q e o g g z) (gq : am_mul Q e o g z q)
    (qt : Smaller Q e o q t) (th : am_mul Q e o t h m)
    (dy : am_mul Q e o d h y) (yy : am_mul Q e o y y k)
    (ke : IntrinsicSum Q k e n) (gv : rpow_at Q e o g g v) (nv : Within Q e o n v)
    (am : am_mul Q e o a m x) (xx : am_mul Q e o x x c)
    (ce : IntrinsicSum Q c e j) (jv : Within Q e o j v)
    (short : OPBatch Q e o d o h s) (long : OPBatch Q e o a o m u) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p u ∧ ¬ CountDvd Q e o p s := by
  have hd := rc_succ (count_one w) two
  have hg := rpow_count gv
  have ha := count_mul w hd hg da
  obtain ⟨_,hs,ns⟩ := op_batch_live w hd (rc_null am_refl) short
  obtain ⟨l,_,sz,_⟩ := rpow_total w (cd_axis w hs) (count_mul w hg hg gg)
  obtain ⟨r,_,gm,_⟩ := rpow_total w (cd_axis w hg) hm
  have lr := op_scan_short w hd hh nh (read_smaller_back w two dg) gg gq qt th dy yy ke
    gv nv short sz gm
  obtain ⟨i,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨b,fac⟩ := op_fact_exists w (count_add w hm hm mm)
  obtain ⟨y',_,bl⟩ := cd_mul w (op_row_counts w fac).2 (op_period_power_count w hs sz)
  exact op_scan_miss w ha hm long mm fac gg gv am xx ce jv hs sz bl
    (op_scan_excess w two hg da hm long mm fac gm (op_pow_live w ns sz) lr bl)

#print axioms op_scan_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
