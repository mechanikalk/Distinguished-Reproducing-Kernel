import BZDual

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b g h j r u v A B J V : X}

/-- Multiplying the abscissa and offset by r² scales the discriminant
    by r⁴ and the squared ordinate by r⁶. This includes the zero scale. -/
theorem bz_scale (w : rw_marked Q e o f M D P)
    (hr : ZRational Q e o r) (rr : am_mul Q e o r r h)
    (hh : am_mul Q e o h h g) (ha : am_mul Q e o h a A)
    (gj : am_mul Q e o g j J) (hv : am_mul Q e o h v V)
    (hb : am_mul Q e o h r b) (bu : am_mul Q e o b u B)
    (dual : BZDual Q e o a j v u) : BZDual Q e o A J V B := by
  obtain ⟨rv,ru,s,d,t,va,⟨z,i,l,ss,jj,ii,ld⟩,vd,uu⟩ := dual
  have rh := zr_mul w hr hr rr
  have ah := ad_axis w hh
  have ag := ad_axis w gj
  obtain ⟨S,hs,_⟩ := am_total w ah s
  obtain ⟨Z,gz,_⟩ := am_total w ag z
  obtain ⟨I,gi,_⟩ := am_total w ag i
  obtain ⟨L,gl,_⟩ := am_total w ag l
  obtain ⟨E,gd,_⟩ := am_total w ag d
  have delta : BZDelta Q e o J S E :=
    ⟨Z,I,L,aq_quad w hh ss hs hs gz,ag_distrib w jj gj gj gi,
      ag_distrib w ii gi gi gl,ag_distrib w ld gl gd gz⟩
  obtain ⟨p,gh,_⟩ := am_total w ag h
  have bb := aq_quad w hh rr hb hb gh
  obtain ⟨T,pt,_⟩ := am_total w (am_closed w gh ah) t
  exact ⟨zr_mul w rh rv hv,zr_mul w (zr_mul w rh hr hb) ru bu,S,E,T,
    ag_distrib w va hv ha hs,delta,aq_quad w (aq_comm w gh ah) vd hv gd pt,
    aq_quad w bb uu bu bu pt⟩

#print axioms bz_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
