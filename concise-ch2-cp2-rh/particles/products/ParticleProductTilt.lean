import ParticleOrbitReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f : X}

/-- A quarter-turn and its adjoint sum to zero and multiply to the unit.
    Thus the inverse of one plus the turn has norm squared one half.
    Using this same reading twice gives a unit label off both axes. -/
theorem particle_product_tilt (w : rw_marked Q e o f M D₀ P) :
    ∃ v a b, ap_value Q e o v v e ∧ ap_value Q e o v e a ∧ ap_value Q e o v f b ∧
      ¬ SameRow Q a o ∧ ¬ SameRow Q b o := by
  have add := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨i,turn⟩ := turn_exists w
  have ai := turn_axis w turn
  obtain ⟨j,aj,ij,_,_⟩ := am_star_total w ai
  obtain ⟨cancel,unit⟩ := turn_star w turn ij
  obtain ⟨c,ei⟩ := add e i
  obtain ⟨d,ej⟩ := add e j
  have ac := an_sum_axis w am_unit ai ei
  have ad := an_sum_axis w am_unit aj ej
  have star := ap_star_add w am_star_one ij ei ej
  obtain ⟨r,cd,_⟩ := am_total w ac d
  have two := az_expand w ei ej cd am_one_left am_one_left (am_one_right w ai) unit
    (an_swap w cancel) (zero e).2
  have nc : ¬ SameRow Q c o := fun co =>
    roc_live w (count_one w) two ((am_zero w cd).mpr (.inl co))
  obtain ⟨a,aa,na,_,ca,_⟩ := am_inverse w ac nc
  obtain ⟨b,_,ab,_,_⟩ := am_star_total w aa
  obtain ⟨p,db,_⟩ := am_total w ad b
  have pe := am_star_congr w (ac_star_product w star ab ca db) am_star_one am_refl
  obtain ⟨h,norm,_⟩ := am_total w aa b
  have rh := aq_quad w ca (am_move w db am_refl am_refl pe) cd norm am_one_left
  have hh := ad_right w (an_group w) two am_one_left am_one_left rh
  obtain ⟨v,_,_,_,af,av⟩ := particle_frame_make w aa aa
  obtain ⟨ve,vf⟩ := ap_coordinates w av af aa
  exact ⟨v,a,a,ap_formula w av af av af ab ab norm norm hh,ve,vf,na,na⟩

#print axioms particle_product_tilt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
