import OPScanPower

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

/-- A prime whose full contribution is missing from the
    factorial times the short scan raised to g² cannot occur
    anywhere in that short scan. -/
theorem op_scan_miss (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hm : rc_count Q e o m)
    (long : OPBatch Q e o a o m u) (mm : IntrinsicSum Q m m j)
    (fac : OPFact Q e o j b) (gg : am_mul Q e o g g z)
    (gv : rpow_at Q e o g g v) (am : am_mul Q e o a m x)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n) (nv : Within Q e o n v)
    (hs : rc_count Q e o s) (sz : rpow_at Q e o s z y)
    (by' : am_mul Q e o b y t) (miss : ¬ CountDvd Q e o u t) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p u ∧ ¬ CountDvd Q e o p s := by
  obtain ⟨_,hu,nu⟩ := op_batch_live w ha (rc_null am_refl) long
  have hb := (op_row_counts w fac).2
  have hy := op_period_power_count w hs sz
  obtain ⟨p,hp,pu,diff⟩ := op_part_miss w hu nu (count_mul w hb hy by') miss
  refine ⟨p,hp,pu,?_⟩
  intro ps
  obtain ⟨k,r,l,q,i,h,f',hk,_,km,ak,rr,le,pi,hq,bh,part⟩ :=
    op_peak_product w ha hm long mm fac hp pu
  have rx := op_within_mul w ha km ak am
  have hr := count_mul w ha hk ak
  have lc := op_mul_limits w (count_mul w ha hm am) hr rx rx rr xx
  have qn := (op_shift w (an_swap w le) (an_swap w ce)).mpr lc
  have hh := op_period_power_count w hp.1 pi
  have hlim := divisor_within w hh (roc_live w (count_mul w hr hr rr) le) hq
  obtain ⟨r',pz,vr⟩ := op_scan_covers w hp gg gv
  have hy' := op_scan_power w hp ps sz pz pi
    (within_trans w hlim (within_trans w qn (within_trans w nv vr)))
  exact diff (op_part_trans part (op_part_dvd w
    (op_pair_dvd w hh hy (cd_self w hb) hy' bh by')))

/-- Strict comparison suffices to exhibit the failed divisibility. -/
theorem op_scan_excess (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g)
    (da : am_mul Q e o d g a) (hm : rc_count Q e o m)
    (long : OPBatch Q e o a o m u) (mm : IntrinsicSum Q m m j)
    (fac : OPFact Q e o j b) (gm : rpow_at Q e o g m r)
    (ny : ¬ SameRow Q y o) (yr : Smaller Q e o y r)
    (by' : am_mul Q e o b y t) : ¬ CountDvd Q e o u t := by
  have hb := (op_row_counts w fac).2
  have nb := (op_band_all w fac).1
  obtain ⟨x,_,br⟩ := cd_mul w hb (op_period_power_count w hg gm)
  have xu := op_batch_lower w two hg da hm long mm fac gm (aq_comm w br (rpow_axis w gm))
  have ha := count_mul w (rc_succ (count_one w) two) hg da
  have hu := (op_batch_live w ha (rc_null am_refl) long).2.1
  exact fun ut => read_no_back w (op_growth_three_scale w hb nb yr by' br)
    (within_trans w xu (divisor_within w hu (aq_live w by' nb ny) ut))

#print axioms op_scan_miss
#print axioms op_scan_excess
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
