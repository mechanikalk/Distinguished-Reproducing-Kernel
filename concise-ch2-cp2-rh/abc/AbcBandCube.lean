import AbcWindowLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c x z u v i j s : X}

/-- With x = a² and z = c², the gap h from x to z gives xh ≤ z².
    Its complement t satisfies xz+t = x²+z². The sum of cubes
    comparison then gives (x+z)t = (a³)²+(c³)². -/
theorem abc_band_cube (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (aa : am_mul Q e o a a x) (cc : am_mul Q e o c c z)
    (ax : am_mul Q e o a x u) (cz : am_mul Q e o c z v)
    (xx : am_mul Q e o x x i) (zz : am_mul Q e o z z j)
    (sum : IntrinsicSum Q x z s) (ac : Within Q e o a c) :
    ∃ t h g y, rc_count Q e o t ∧ rc_count Q e o h ∧ IntrinsicSum Q x h z ∧
      am_mul Q e o x h g ∧ IntrinsicSum Q t g j ∧ am_mul Q e o s t y ∧
      ∃ A B, am_mul Q e o u u A ∧ am_mul Q e o v v B ∧ IntrinsicSum Q A B y := by
  have hx := count_mul w ha ha aa
  have hz := count_mul w hc hc cc
  have hi := count_mul w hx hx xx
  have hj := count_mul w hz hz zz
  have hs := count_add w hx hz sum
  obtain ⟨h,hh,xh⟩ := abc_mul_mono w ha hc ac ac aa cc
  obtain ⟨g,_,prod⟩ := cd_mul w hx hh
  obtain ⟨t,ht,gt⟩ := abc_mul_mono w hx hz ⟨h,hh,xh⟩ ⟨x,hx,an_swap w xh⟩ prod zz
  obtain ⟨p,hp,xz⟩ := cd_mul w hx hz
  have ig := ag_distrib w xh xx prod xz
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,pt⟩ := plus p t
  have ij := az_rotate w ig gt pt
  obtain ⟨A,_,xi⟩ := cd_mul w hx hi
  obtain ⟨B,_,zj⟩ := cd_mul w hz hj
  obtain ⟨Y,AB⟩ := plus A B
  obtain ⟨G,_,ps⟩ := cd_mul w hp hs
  obtain ⟨K,_,sk⟩ := cd_mul w hs (count_add w hi hj ij)
  obtain ⟨y,_,st⟩ := cd_mul w hs ht
  have YG := abc_lift_step w hx hz sum xz hx hz sum xx zz ij xi zj AB ps sk
  have Gy := ag_distrib w pt (aq_comm w ps (cd_axis w hs)) st sk
  have Yy := (an_group w).cancel (an_swap w YG) Gy am_refl
  exact ⟨t,h,g,y,ht,hh,xh,prod,an_swap w gt,st,A,B,aq_quad w aa xx ax ax xi,
    aq_quad w cc zz cz cz zj,(ag_rows w am_refl am_refl Yy).mp AB⟩

#print axioms abc_band_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
