import BWnShiftScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {F G R : X → X → Prop} {A B h g : X}

/-- The first 2l positions contain the whole comparison prefix.
    At twice scale k, even charging this larger prefix costs at most l. -/
theorem bwn_shift_price (w : rw_marked Q e o f M D P)
    (out : BOData Q e o R)
    (pos : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → R i u → rc_count Q e o u)
    (hk : rc_count Q e o k) (kd : IntrinsicSum Q k k d)
    (rare : ∀ n u v, rc_count Q e o n → Within Q e o b n →
      BOScan Q e o R o n u → am_mul Q e o d u v → Within Q e o v n)
    (hl : rc_count Q e o l) (bl : Within Q e o b l) (hi : rc_count Q e o i)
    (rl : Within Q e o r l) (jl : Within Q e o j l)
    (rj : IntrinsicSum Q r j i) (cnt : BOScan Q e o R o i c)
    (kc : am_mul Q e o k c v) : Within Q e o v l := by
  obtain ⟨t,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  have ht := count_add w hl hl ll
  obtain ⟨u,scan⟩ := bo_exists w out (rc_null am_refl) ht
  have it := bds_harmonic_add w rl jl rj ll
  have cu := (bsz_flat_mono w out pos hi ht it cnt scan).2
  have hu := (bsz_flat_mono w out pos ht ht (bo_inside w) scan scan).1
  obtain ⟨y,hy,ku⟩ := cd_mul w hk hu
  obtain ⟨z,_,du⟩ := cd_mul w (count_add w hk hk kd) hu
  have cost := rare t u z ht (within_trans w bl ⟨l,hl,ll⟩) scan du
  obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
  exact within_trans w (be_mono w hk cu kc ku)
    (be_order w (rc_succ (count_one w) two) (ri_two_live w two) hy hl
      ((ri_double w two).mpr (ad_right w (an_group w) kd ku ku du))
      ((ri_double w two).mpr ll) cost)

/-- Charge each term to its position. A nonzero exception count pays
    for the full linear bound, including the magnification m. -/
theorem bwn_shift_term (w : rw_marked Q e o f M D P)
    (linear : BGrLinear Q e o c G) (hc : rc_count Q e o c) (hm : rc_count Q e o m)
    (hn : rc_count Q e o n) (mc : am_mul Q e o m c k) (kn : am_mul Q e o k n s)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (qn : Within Q e o q n)
    (hit : G q a) (hu : rc_count Q e o u) (ma : am_mul Q e o m a x)
    (sy : am_mul Q e o s u y) (ny : IntrinsicSum Q n y d)
    (good : SameRow Q u o → Box Q e o x q) : Box Q e o x d := by
  have hk := count_mul w hm hc mc
  have hs := count_mul w hk hn kn
  rcases hs_row_cases w u o with uo|nu
  · exact be_extent w (within_trans w qn ⟨y,count_mul w hs hu sy,ny⟩) (good uo)
  obtain ⟨v,_,cq⟩ := cd_mul w hc hq
  obtain ⟨r,_,kq⟩ := cd_mul w hk hq
  have ry := within_trans w (be_mono w hk qn kq kn)
    (be_mono w hs (be_pos w hu nu) (am_one_right w (cd_axis w hs)) sy)
  exact be_extent w (within_trans w ry ⟨n,hn,an_swap w ny⟩)
    (bq_box_mul w (be_self w hm) (linear q a v hq nq hit cq) ma (bhc_assoc w mc cq kq))

#print axioms bwn_shift_price
#print axioms bwn_shift_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
