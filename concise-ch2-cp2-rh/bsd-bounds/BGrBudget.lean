import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n a d r u v l z t c g h b x y : X}

/-- Twice the contribution (2 a n) d² is n times the cutoff 4 a d².
    Once the cutoff is reached that product fits the endpoint square. -/
theorem bgr_budget (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (ha : rc_count Q e o a) (hd : rc_count Q e o d)
    (dd : am_mul Q e o d d r) (ar : am_mul Q e o a r u)
    (uu : IntrinsicSum Q u u v) (vv : IntrinsicSum Q v v l)
    (ln : Within Q e o l n) (nn : am_mul Q e o n n z)
    (nt : IntrinsicSum Q n n t) (at' : am_mul Q e o a t c)
    (cd : am_mul Q e o c d g) (gd : am_mul Q e o g d h)
    (hh : IntrinsicSum Q h h b) : Within Q e o b z := by
  have grp := an_group w
  have hu := count_mul w ha (count_mul w hd hd dd) ar
  have hv := count_add w hu hu uu
  have ta := aq_comm w at' (cd_axis w (count_add w hn hn nt))
  have tu := bhc_assoc w ta ar (bhc_assoc w cd dd gd)
  obtain ⟨i,_,nu⟩ := cd_mul w hn hu
  obtain ⟨j,_,nv⟩ := cd_mul w hn hv
  have jh := grp.single (ag_distrib w uu nu nu nv) (ad_right w grp nt nu nu tu)
  have nh := am_move w nv am_refl am_refl jh
  obtain ⟨m,_,nl⟩ := cd_mul w hn (count_add w hv hv vv)
  have mb := grp.single (ag_distrib w vv nh nh nl) hh
  exact be_mono w hn ln (am_move w nl am_refl am_refl mb) nn

/-- If each doubled summand fits z, so does every whole reading below
    their sum. The negative case needs no division. -/
theorem bgr_half (w : rw_marked Q e o f M D P)
    (hx : Whole Q e o x) (hz : rc_count Q e o z)
    (et : Within Q e o x t) (ty : IntrinsicSum Q y h t)
    (yy : IntrinsicSum Q y y u) (hh : IntrinsicSum Q h h b)
    (uz : Within Q e o u z) (bz : Within Q e o b z) : Within Q e o x z := by
  rcases hx with hx|⟨a,ha,ax⟩
  · have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨q,two⟩ := plus e e
    obtain ⟨i,xx⟩ := plus x x
    obtain ⟨j,tt⟩ := plus t t
    obtain ⟨m,zz⟩ := plus z z
    have ij := bds_harmonic_add w et et xx tt
    have jm := bds_harmonic_add w uz bz (bp_grid w ty ty tt yy hh) zz
    exact be_order w (rc_succ (count_one w) two) (ri_two_live w two) hx hz
      ((ri_double w two).mpr xx) ((ri_double w two).mpr zz) (within_trans w ij jm)
  exact within_trans w ⟨a,ha,an_swap w ax⟩
    ⟨z,hz,((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1⟩

#print axioms bgr_budget
#print axioms bgr_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
