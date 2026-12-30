import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b i j k l m n r t u x y z : X}

/-- At an endpoint no larger than twice n, a square bound at eight
    times the magnification covers the doubled reading of either sign. -/
theorem bgr_endpoint (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : IntrinsicSum Q m m i)
    (ii : IntrinsicSum Q i i j) (jj : IntrinsicSum Q j j l)
    (hn : rc_count Q e o n) (nt : IntrinsicSum Q n n t)
    (ha : rc_count Q e o a) (at' : Within Q e o a t)
    (aa : am_mul Q e o a a r) (nn : am_mul Q e o n n z)
    (hu : Whole Q e o u) (lu : am_mul Q e o l u y) (bound : Box Q e o y r)
    (km : SameRow Q k m ∨ IntrinsicSum Q m k o)
    (ku : am_mul Q e o k u x) (xx : IntrinsicSum Q x x b) :
    Within Q e o b z := by
  have grp := an_group w
  obtain ⟨d,two⟩ := grp.reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  have ht := count_add w hn hn nt
  have hi := count_add w hm hm mm
  have hj := count_add w hi hi ii
  obtain ⟨q,hq,tn⟩ := cd_mul w ht hn
  obtain ⟨v,_,tt⟩ := cd_mul w ht ht
  obtain ⟨s,iu,_⟩ := am_total w (cd_axis w hi) u
  obtain ⟨p,ju,_⟩ := am_total w (cd_axis w hj) u
  have pv := be_drop w hd nd hq (whole_mul w (.inl hj) hu ju)
    ((ri_double w two).mpr (ad_right w grp jj ju ju lu))
    ((ri_double w two).mpr (ag_distrib w nt tn tn tt))
    (be_extent w (be_both w ha ht at' aa tt) bound)
  have sz := be_drop w hd nd (count_mul w hn hn nn) (whole_mul w (.inl hi) hu iu)
    ((ri_double w two).mpr (ad_right w grp ii iu iu ju))
    ((ri_double w two).mpr (ad_right w grp nt nn nn tn)) pv
  rcases km with eq|neg
  · have mu := am_move w ku eq am_refl am_refl
    exact bk_upper w (bo_box w (grp.single (ad_right w grp mm mu mu iu) xx) sz)
  obtain ⟨h,mu,_⟩ := am_total w (cd_axis w hm) u
  have hx := ad_right w grp neg mu ku am_zero_left
  have sb := bp_grid w hx hx (grp.reversible.toProbeSum.zero (ra_origin w) o).1
    (ad_right w grp mm mu mu iu) xx
  exact bk_upper w (be_neg w sb sz)

#print axioms bgr_endpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
