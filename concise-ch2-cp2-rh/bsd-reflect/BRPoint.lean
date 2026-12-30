import BZReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h k l n r x A U : X}

/-- Scaling the abscissa by r² and the ordinate by r³ multiplies
    both sides of the point equation by the same sixth power. -/
theorem br_point (w : rw_marked Q e o f M D P)
    (hr : ZRational Q e o r) (rr : am_mul Q e o r r h)
    (rh : am_mul Q e o r h b) (hc : am_mul Q e o h h g)
    (gh : am_mul Q e o g h l) (lc : am_mul Q e o l c k)
    (hx : am_mul Q e o h x a) (bu : am_mul Q e o b U A)
    (pt : BJPoint Q e o c x U) : BJPoint Q e o k a A := by
  obtain ⟨rx,rU,t,j,xt,uu,tc⟩ := pt
  have rat := zr_mul w hr hr rr
  have hg := aq_comm w gh (ad_axis w hc)
  have cube : hs_cube Q e o h l := ⟨g,hc,hg⟩
  have bb := aq_quad w rr hc rh rh hg
  obtain ⟨T,lt,_⟩ := am_total w (ad_axis w lc) t
  obtain ⟨J,lj,_⟩ := am_total w (ad_axis w lc) j
  exact ⟨zr_mul w rat rx hx,zr_mul w (zr_mul w hr rat rh) rU bu,T,J,
    hs_cube_product w cube xt hx lt,aq_quad w bb uu bu bu lj,ag_distrib w tc lt lc lj⟩

/-- The two cube readings force the change in the constant term. -/
theorem br_cube (w : rw_marked Q e o f M D P)
    (hh : am_mul Q e o h h g) (gh : am_mul Q e o g h l)
    (hn : am_mul Q e o h n d) (old : hs_cube Q e o n c)
    (new : hs_cube Q e o d k) : am_mul Q e o l c k := by
  have ah := ad_axis w hh
  have cube : hs_cube Q e o h l := ⟨g,hh,aq_comm w gh ah⟩
  obtain ⟨_,lc,_⟩ := am_total w (am_closed w gh ah) c
  obtain ⟨_,dd,dt⟩ := hs_cube_product w cube old hn lc
  obtain ⟨_,sq,dk⟩ := new
  exact am_move w lc am_refl am_refl (am_congr w dt dk am_refl (am_congr w dd sq am_refl am_refl))

#print axioms br_point
#print axioms br_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
