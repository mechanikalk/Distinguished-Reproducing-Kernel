import OPTwoBounds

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

/-- Suppose c n ≤ z b, with c = z+h = h m and h positive.
    The next pass removes y with (m+1)y ≤ b. If g=b−y were at
    most n, we would have c y ≤ h n ≤ z y. This forces y=0
    and then n=0. -/
theorem op_deficit (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hy : rc_count Q e o y) (hg : rc_count Q e o g)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hm : rc_count Q e o m) (hz : rc_count Q e o z)
    (zh : IntrinsicSum Q z h c) (hm' : am_mul Q e o h m c)
    (me : IntrinsicSum Q m e x) (xr : Within Q e o x r)
    (cn : am_mul Q e o c n u) (zb : am_mul Q e o z b v) (uv : Within Q e o u v)
    (yg : IntrinsicSum Q y g b) (ry : am_mul Q e o r y k) (kb : Within Q e o k b) :
    ¬ Within Q e o g n := by
  intro gn
  obtain ⟨a,_,my⟩ := cd_mul w hm hy
  obtain ⟨i,_,xy⟩ := cd_mul w (rc_succ hm me) hy
  have ya := an_swap w (ad_right w (an_group w) me my am_one_left xy)
  have an' := within_trans w ((op_shift w ya yg).mp (op_target_bound w hy xr xy ry kb)) gn
  obtain ⟨j,_,cy⟩ := cd_mul w (count_add w hz hh zh) hy
  obtain ⟨l,_,ln⟩ := cd_mul w hh hn
  have jl := op_within_mul w hh an' (op_reassociate w hm' my cy) ln
  obtain ⟨p,_,zn⟩ := cd_mul w hz hn
  obtain ⟨q,_,zg⟩ := cd_mul w hz hg
  obtain ⟨t,_,zy⟩ := cd_mul w hz hy
  obtain ⟨s,pt⟩ := (an_group w).reversible.toProbeSum.total p t
  have tq := ag_distrib w yg zy zg zb
  have vs := (op_shift w tq (an_swap w pt)).mpr (op_within_mul w hz gn zg zn)
  have pl := ad_right w (an_group w) zh zn ln cn
  have lt := (op_shift w pl pt).mp (within_trans w uv vs)
  obtain ⟨a',ha',ay⟩ := cd_mul w hh hy
  have ta := ad_right w (an_group w) zh zy ay cy
  have tj := count_bound_antisymm w ⟨a',ha',ta⟩ (within_trans w jl lt)
  have ao := (an_group w).cancel ta ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2
    (am_rev tj)
  have yo := ((am_zero w ay).mp ao).resolve_left nh
  obtain ⟨b',hb',lb⟩ := lt
  have lo := (ro_proper w (roc_nonnegative w (count_mul w hh hn ln)) (roc_nonnegative w hb')
    ((ag_rows w am_refl am_refl ((am_zero w zy).mpr (.inr yo))).mp lb)).1
  exact nn (((am_zero w ln).mp lo).resolve_left nh)

#print axioms op_deficit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
