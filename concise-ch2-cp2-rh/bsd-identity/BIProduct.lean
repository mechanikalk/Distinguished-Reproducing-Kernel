import BSDReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u h v g n t U H V G d c : X}

/-- Scaling both columns by t multiplies their oriented area by t²,
    including when the multiplier is zero. -/
theorem bi_det (w : rw_marked Q e o f M D P)
    (area : Area Q e o u h v g n)
    (tu : am_mul Q e o t u U) (tv : am_mul Q e o t v V)
    (th : am_mul Q e o t h H) (tg : am_mul Q e o t g G)
    (tt : am_mul Q e o t t d) (dn : am_mul Q e o d n c) :
    Area Q e o U H V G c := by
  obtain ⟨a,b,ug,vh,prev⟩ := area
  obtain ⟨_,da,_⟩ := am_total w (ad_axis w dn) a
  obtain ⟨_,db,_⟩ := am_total w (ad_axis w dn) b
  exact ⟨_,_,aq_quad w tt ug tu tg da,aq_quad w tt vh tv th db,
    ag_distrib w prev db dn da⟩

#print axioms bi_det
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
