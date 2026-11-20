import Drk.Papers.NoFreeParameters.RealProducedMarkerResponse

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL RealSliceResponseAudit RealProducedMarkerResponse

-- The literal enriched compact output section varies nontrivially at a fixed probe.
example : HasDerivAt (fun t : ℝ => restrictedMarker true t halfProbe) (3 / 4) 0 :=
  actual_marker_response true

-- The noncompact calculation uses the same finite probe and the same velocity.
example : HasDerivAt (fun t : ℝ => restrictedMarker false t halfProbe) (3 / 4) 0 :=
  actual_marker_response false

-- This response and zero native primitive carrier coexist on the same actual section.
example (compact : Bool) :
    deriv (fun t : ℝ => restrictedMarker compact t halfProbe) 0 ≠ 0 ∧
    RealBoundaryResponse.carrier (restrictedMarker compact 0) (realAnchor 0) = ⊥ :=
  ⟨actual_marker_response_nonzero compact, actual_real_carrier_zero compact 0⟩

-- The ordinary velocity itself witnesses failure of the metric-normal test.
example (compact : Bool) :
    RealBoundaryResponse.sectionJet (restrictedMarker compact 0) (realAnchor 0)
      ordinaryVelocity = 0 ∧ inner ℝ ordinaryVelocity ordinaryVelocity = 1 :=
  (ordinary_velocity_jet_and_metric compact).2

-- The same literal section has a constant co-moving evaluation, canceled
-- nonzero spatial partials, and zero native primitive carrier simultaneously.
example (compact : Bool) :
    (∀ t, restrictedMarker compact t (movingProbe t) = 1) ∧
    HasDerivAt (fun t : ℝ => restrictedMarker compact 0 (movingProbe t)) (-3 / 4) 0 ∧
    RealBoundaryResponse.carrier (restrictedMarker compact 0) (realAnchor 0) = ⊥ :=
  ⟨simultaneous_marker_value compact, frozen_marker_response compact,
    actual_real_carrier_zero compact 0⟩

#print axioms actual_marker_formula
#print axioms compact_marker_derivative
#print axioms noncompact_marker_derivative
#print axioms actual_marker_response
#print axioms actual_marker_response_nonzero
#print axioms simultaneous_marker_value
#print axioms frozen_marker_response
#print axioms actual_two_partial_balance
#print axioms ordinary_velocity_jet_and_metric
#print axioms ordinary_velocity_not_jet_normal
