import RHProjection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d n p q s t x y : X}

/-- Pairing two reciprocals gives the reciprocal of the mixed denominator q·s*. -/
theorem inverse_mixed (w : rw_marked Q e o f M D P)
    (qx : am_mul Q e o q x e) (sy : am_mul Q e o s y e)
    (sb : am_star Q e o s b) (qb : am_mul Q e o q b d)
    (xy : ap_value Q e o x y a) : am_mul Q e o d a e := by
  obtain ⟨u,ba,_⟩ := am_total w (am_star_axis w (am_star_rev w sb)) a
  obtain ⟨_,qu,_⟩ := am_total w (ad_axis w qx) u
  have ee := ap_linear w (aq_second w xy sb sy ba) qx qu
  exact am_move w (am_compose w qb ba qu) am_refl am_refl (ap_unique w ee (ap_scalar w am_unit))

/-- When s = p·q, the mixed denominator q·s* is N(q)·p*. -/
theorem step_mixed (w : rw_marked Q e o f M D P)
    (nq : NormAt Q e o q n) (pq : am_mul Q e o p q s)
    (pt : am_star Q e o p t) (sb : am_star Q e o s b)
    (qb : am_mul Q e o q b d) : am_mul Q e o n t d := by
  obtain ⟨u,qu,m⟩ := nq
  obtain ⟨_,tu,_⟩ := am_total w (am_star_axis w (am_star_rev w pt)) u
  have eq := am_star_congr w (ac_star_product w pt qu pq tu) sb am_refl
  have ut := aq_comm w (am_move w tu am_refl am_refl eq) (am_star_axis w (am_star_rev w qu))
  exact am_compose w m ut qb

#print axioms inverse_mixed
#print axioms step_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
