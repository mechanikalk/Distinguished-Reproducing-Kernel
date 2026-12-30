import RHPolarAngular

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
variable {h g A B C U V T : X}


/-- Multiplication by a fixed scalar multiplies all three coordinates,
    with no nonzero condition on the scalar. -/
theorem polar_angular_scale (w : rw_marked Q e o f M D P)
    (ha : PolarAngularAt Q e o f i a u v t) (sr : am_star Q e o r r)
    (ra : am_mul Q e o r a b) (ru : am_mul Q e o r u x)
    (rv : am_mul Q e o r v y) (rt : am_mul Q e o r t z) :
    PolarAngularAt Q e o f i b x y z := by
  obtain ⟨su,sv,st,p,q,h,ae,iu,af,it,vh⟩ := ha
  obtain ⟨l,ix,_⟩ := am_total w (ad_axis w iu) x
  obtain ⟨k,iz,_⟩ := am_total w (ad_axis w it) z
  obtain ⟨m,rq,_⟩ := am_total w (ad_axis w ra) q
  have rp := aq_quad w am_one_left ru am_one_left iu ix
  have rh := aq_quad w am_one_left rt am_one_left it iz
  exact ⟨ac_star_product w sr su ru ru,ac_star_product w sr sv rv rv,
    ac_star_product w sr st rt rt,l,m,k,ap_linear w ae ra rp,ix,ap_linear w af ra rq,iz,
    ag_distrib w vh rv rh rq⟩

theorem polar_angular_add (w : rw_marked Q e o f M D P)
    (ha : PolarAngularAt Q e o f i a u v t) (hb : PolarAngularAt Q e o f i b x y z)
    (ab : IntrinsicSum Q a b c) (ux : IntrinsicSum Q u x U)
    (vy : IntrinsicSum Q v y V) (tz : IntrinsicSum Q t z T) :
    PolarAngularAt Q e o f i c U V T := by
  obtain ⟨su,sv,st,p,q,h,ae,iu,af,it,vh⟩ := ha
  obtain ⟨sx,sy,sz,r,s,k,be,ix,bf,iz,yk⟩ := hb
  obtain ⟨l,iU,_⟩ := am_total w (ad_axis w iu) U
  obtain ⟨m,iT,_⟩ := am_total w (ad_axis w it) T
  obtain ⟨j,qs⟩ := (an_group w).reversible.toProbeSum.total q s
  exact ⟨ap_star_add w su sx ux ux,ap_star_add w sv sy vy vy,ap_star_add w st sz tz tz,
    l,j,m,ap_add w ae be ab (ag_distrib w ux iu ix iU),iU,ap_add w af bf ab qs,iT,
    raq_medial w vh yk vy (ag_distrib w tz it iz iT) qs⟩

/-- The three scalar equations characterize the actual scaled row. -/
theorem polar_angular_scale_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (ha : PolarAngularAt Q e o f i a u v t)
    (hb : PolarAngularAt Q e o f i b x y z) (sr : am_star Q e o r r) :
    am_mul Q e o r a b ↔
      am_mul Q e o r u x ∧ am_mul Q e o r v y ∧ am_mul Q e o r t z := by
  have rr := am_star_axis w sr
  constructor
  · intro ra
    obtain ⟨U,ru,_⟩ := am_total w rr u
    obtain ⟨V,rv,_⟩ := am_total w rr v
    obtain ⟨T,rt,_⟩ := am_total w rr t
    have hc := polar_angular_scale w ha sr ra ru rv rt
    obtain ⟨rfl,rfl,rfl⟩ := (polar_angular_same w pin hi hc hb).mp am_refl
    exact ⟨ru,rv,rt⟩
  rintro ⟨ru,rv,rt⟩
  obtain ⟨c,ra,_⟩ := am_total w rr a
  have hc := polar_angular_scale w ha sr ra ru rv rt
  exact am_move w ra am_refl am_refl ((polar_angular_same w pin hi hc hb).mpr ⟨rfl,rfl,rfl⟩)

theorem polar_angular_add_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (ha : PolarAngularAt Q e o f i a u v t)
    (hb : PolarAngularAt Q e o f i b x y z) (hc : PolarAngularAt Q e o f i c U V T) :
    IntrinsicSum Q a b c ↔ IntrinsicSum Q u x U ∧ IntrinsicSum Q v y V ∧ IntrinsicSum Q t z T := by
  have add := (an_group w).reversible.toProbeSum.total
  constructor
  · intro ab
    obtain ⟨p,ux⟩ := add u x
    obtain ⟨q,vy⟩ := add v y
    obtain ⟨r,tz⟩ := add t z
    have hd := polar_angular_add w ha hb ab ux vy tz
    obtain ⟨rfl,rfl,rfl⟩ := (polar_angular_same w pin hi hd hc).mp am_refl
    exact ⟨ux,vy,tz⟩
  rintro ⟨ux,vy,tz⟩
  obtain ⟨d,ab⟩ := add a b
  have hd := polar_angular_add w ha hb ab ux vy tz
  have dc := (polar_angular_same w pin hi hd hc).mpr ⟨rfl,rfl,rfl⟩
  exact (ag_rows w am_refl am_refl dc).mp ab

#print axioms polar_angular_scale
#print axioms polar_angular_add
#print axioms polar_angular_scale_iff
#print axioms polar_angular_add_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
