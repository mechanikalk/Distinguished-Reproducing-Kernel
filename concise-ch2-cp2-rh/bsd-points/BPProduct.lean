import BPTangent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y z d a b c r s t l k h u A B C : X}

/-- Multiply the three ordinate identities and regroup the horizontal
    distances. Their product is the square of the intercept. Only that
    intercept must be live to recover the square of the quotient. -/
theorem bp_product (w : rw_marked Q e o f M D P)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (rz : ZRational Q e o z) (rd : ZRational Q e o d) (nd : ¬ SameRow Q d o)
    (x2 : am_mul Q e o x x a) (y2 : am_mul Q e o y y b) (z2 : am_mul Q e o z z c)
    (ra : am_mul Q e o r A a) (sb : am_mul Q e o s B b) (tc : am_mul Q e o t C c)
    (rs : am_mul Q e o r s l) (prod : am_mul Q e o l t k) (dd : am_mul Q e o d d k)
    (ab : am_mul Q e o A B h) (hc : am_mul Q e o h C u) :
    ∃ v, ZRational Q e o v ∧ am_mul Q e o v v u := by
  obtain ⟨p,xy,_⟩ := am_total w (ad_axis w x2) y
  have rp := zr_mul w rx ry xy
  obtain ⟨_,pz,_⟩ := am_total w (zr_axis w rp) z
  obtain ⟨_,lh,_⟩ := am_total w (ad_axis w prod) h
  obtain ⟨_,ku,_⟩ := am_total w (am_closed w dd (ad_axis w dd)) u
  have pp := rr_square_product w x2 y2 xy (aq_quad w rs ab ra sb lh)
  have full := rr_square_product w pp z2 pz (aq_quad w prod hc lh tc ku)
  exact bp_square_distance w rd (zr_mul w rp rz pz) nd dd ku full

/-- On a line through the anchor the other distances multiply to
    the anchor trace itself. The two ordinates give the square directly. -/
theorem bp_anchor_product (w : rw_marked Q e o f M D P)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (x2 : am_mul Q e o x x a) (y2 : am_mul Q e o y y b)
    (ra : am_mul Q e o r A a) (sb : am_mul Q e o s B b)
    (rs : am_mul Q e o r s C) (ab : am_mul Q e o A B h) (hc : am_mul Q e o h C u) :
    ∃ v, ZRational Q e o v ∧ am_mul Q e o v v u := by
  obtain ⟨v,xy,_⟩ := am_total w (ad_axis w x2) y
  have ch := aq_comm w hc (am_closed w rs (ad_axis w sb))
  exact ⟨v,zr_mul w rx ry xy,rr_square_product w x2 y2 xy (aq_quad w rs ab ra sb ch)⟩

#print axioms bp_product
#print axioms bp_anchor_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
