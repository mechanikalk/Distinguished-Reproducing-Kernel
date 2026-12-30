import ParticleRay

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f b c d r s t u v x y z B C W Y : X}

/-- Group the square as (1 + u²) + 2u. Multiplication by 1 + u
    then puts 1 + 3u² and 3u + u³ in the two parity classes. -/
theorem particle_cube_parts (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (uu : am_mul Q e o u u Y) (uy : am_mul Q e o u Y W)
    (tu : am_mul Q e o t u B) (ty : am_mul Q e o t Y C)
    (eu : IntrinsicSum Q e u v) (cube : hs_cube Q e o v z) :
    ∃ g k, IntrinsicSum Q e C g ∧ IntrinsicSum Q B W k ∧ IntrinsicSum Q g k z := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have ar := an_sum_axis w am_unit am_unit two
  have au := ad_axis w uu
  obtain ⟨A,vv,va⟩ := cube
  obtain ⟨D,ru,_⟩ := am_total w ar u
  obtain ⟨T,ry,_⟩ := am_total w ar Y
  obtain ⟨E,ey⟩ := add e Y
  obtain ⟨_,uv,_⟩ := am_total w au v
  have double := ad_right w law two am_one_left am_one_left ru
  have plus := ag_distrib w eu (am_one_right w au) uu uv
  have ed := raq_medial w eu (an_swap w plus) ey double
    (ad_right w law eu am_one_left uv vv)
  obtain ⟨F,ue,_⟩ := am_total w au E
  obtain ⟨_,ua,_⟩ := am_total w au A
  have uw := ag_distrib w ey (am_one_right w au) uy ue
  have ft := ag_distrib w ed ue (raq_cross w ru uu ry) ua
  obtain ⟨g,et⟩ := add E T
  obtain ⟨k,bw⟩ := add B W
  have ec := az_rotate w ey (ad_right w law (an_swap w three) am_one_left ry ty) et
  have df := az_rotate w (ad_right w law three ru am_one_left tu) uw bw
  exact ⟨g,k,ec,bw,raq_medial w ed (an_swap w ft) et df
    (ad_right w law eu am_one_left ua va)⟩

/-- At every scalar displacement s, the selected compact cubic
    evaluates the same four coefficients 1, 3x, 3x² and x³.
    The calculation needs no division by s or x. -/
theorem particle_expand (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (xx : am_mul Q e o x x y) (xy : am_mul Q e o x y d)
    (tx : am_mul Q e o t x b) (ty : am_mul Q e o t y c)
    (sx : am_mul Q e o s x u) (eu : IntrinsicSum Q e u v)
    (cube : hs_cube Q e o v z) : RayValue Q e o s e b c d z := by
  have rs := ad_axis w sx
  obtain ⟨S,ss,_⟩ := am_total w rs s
  have rS := am_closed w ss rs
  obtain ⟨Y,sy,_⟩ := am_total w rS y
  obtain ⟨C,sc,_⟩ := am_total w rS c
  obtain ⟨V,sd,_⟩ := am_total w rS d
  obtain ⟨B,sb,_⟩ := am_total w rs b
  obtain ⟨W,sv,_⟩ := am_total w rs V
  have uu := aq_quad w ss xx sx sx sy
  have uy := am_compose w sx (raq_cross w sy xy sd) sv
  obtain ⟨g,k,ec,bw,gk⟩ := particle_cube_parts w two three uu uy
    (raq_cross w sx tx sb) (raq_cross w sy ty sc) eu cube
  obtain ⟨h,bv⟩ := (an_group w).reversible.toProbeSum.total b V
  obtain ⟨_,sh,_⟩ := am_total w rs h
  have sk := am_move w sh am_refl am_refl ((an_group w).single (ag_distrib w bv sb sv sh) bw)
  exact ⟨S,C,V,g,h,k,ss,sc,sd,ec,bv,sk,gk⟩

#print axioms particle_cube_parts
#print axioms particle_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
