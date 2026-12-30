import AbcMirrorLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d A C u z y x E G Z r s : X}

/-- The outer branch has roots U = 2uz and Z = u²+z². Its two
    diagonals are the squares of the previous gap and sum. -/
theorem abc_ray_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (AC : IntrinsicSum Q A C Z) (ZZ : am_mul Q e o Z Z G)
    (prod : am_mul Q e o A C r) (dr : am_mul Q e o d r s) (ds : am_mul Q e o d s E)
    (hu : rc_count Q e o u) (hz : rc_count Q e o z)
    (uu : am_mul Q e o u u A) (zz : am_mul Q e o z z C)
    (hy : rc_count Q e o y) (yu : IntrinsicSum Q y u z) (zu : IntrinsicSum Q z u x) :
    ∃ U X' Y,
      rc_count Q e o U ∧ rc_count Q e o Z ∧ am_mul Q e o U U E ∧ am_mul Q e o Z Z G ∧
      am_mul Q e o x x X' ∧ am_mul Q e o y y Y ∧ IntrinsicSum Q Y U Z ∧
      IntrinsicSum Q Z U X' := by
  have hd := rc_succ (count_one w) two
  have hx := count_add w hz hu zu
  have hA := count_mul w hu hu uu
  have hZ := count_add w hA (count_mul w hz hz zz) AC
  obtain ⟨t,ht,uz⟩ := cd_mul w hu hz
  obtain ⟨U,hU,dt⟩ := cd_mul w hd ht
  obtain ⟨v,_,dd⟩ := cd_mul w hd hd
  have tt := aq_quad w uu zz uz uz prod
  have UU := aq_quad w dd tt dt dt (am_compose w dd dr ds)
  have dbl := (ri_double w two).mp dt
  obtain ⟨X',_,xx⟩ := cd_mul w hx hx
  obtain ⟨Y,_,yy⟩ := cd_mul w hy hy
  refine ⟨U,X',Y,hU,hZ,UU,ZZ,xx,yy,?_,?_⟩
  · obtain ⟨g,_,uy⟩ := cd_mul w hu hy
    obtain ⟨h,_,zy⟩ := cd_mul w hz hy
    obtain ⟨m,gt⟩ := (an_group w).reversible.toProbeSum.total g t
    have Yg := ad_right w (an_group w) yu yy uy zy
    have gA := ag_distrib w yu uy uu uz
    have ht' := ag_distrib w yu zy (aq_comm w uz (cd_axis w hz)) zz
    have Ym := az_rotate w Yg gt ht'
    have Am := az_rotate w (an_swap w gA) gt dbl
    exact az_rotate w Ym (an_swap w Am) (an_swap w AC)
  obtain ⟨p,_,ux⟩ := cd_mul w hu hx
  obtain ⟨q,_,zx⟩ := cd_mul w hz hx
  have At := ag_distrib w (an_swap w zu) uu uz ux
  have Ct := ag_distrib w zu zz (aq_comm w uz (cd_axis w hz)) zx
  have pq := ad_right w (an_group w) (an_swap w zu) ux zx xx
  exact raq_medial w At Ct AC dbl pq

#print axioms abc_ray_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
