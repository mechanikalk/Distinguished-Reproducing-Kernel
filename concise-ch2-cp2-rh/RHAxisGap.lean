import RHNorm
import Geometry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p q n m a b g x d u v : X}

/-- The diagonal pairing of a scalar is its recovered norm. -/
theorem norm_pair_axis (w : rw_marked Q e o f M D P) (pn : NormAt Q e o p n) :
    ap_value Q e o p p n := by
  obtain ⟨_,star,mul⟩ := pn
  exact hs_pair_product w (am_star_rev w star) mul

/-- On a scalar line the two mixed pairings multiply to the product
    of the norms, so the Gram determinant of the two vectors vanishes. -/
theorem axis_product (w : rw_marked Q e o f M D P)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (pq : ap_value Q e o p q a) (qp : ap_value Q e o q p b)
    (nm : am_mul Q e o n m g) : am_mul Q e o a b g := by
  obtain ⟨r,sr,pr⟩ := pn
  obtain ⟨s,ss,qs⟩ := qm
  have rs := am_star_axis w (am_star_rev w ss)
  obtain ⟨_,ps',_⟩ := am_total w (ad_axis w pr) s
  obtain ⟨_,qr',_⟩ := am_total w (ad_axis w qs) r
  have ps := am_move w ps' am_refl am_refl (ap_unique w (hs_pair_product w (am_star_rev w ss) ps') pq)
  have qr := am_move w qr' am_refl am_refl (ap_unique w (hs_pair_product w (am_star_rev w sr) qr') qp)
  exact aq_quad w pr (aq_comm w qs rs) ps (aq_comm w qr (am_star_axis w (am_star_rev w sr))) nm

#print axioms norm_pair_axis
#print axioms axis_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
