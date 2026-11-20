import Drk.Papers.NoFreeParameters.RealSliceResponseAudit

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Drk.FPL RealSliceResponseAudit GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualPhaseResponseLine SpecifiedPrimitiveResponse

-- Both signs restrict the actual indexed produced marker to the native real one.
example (t : ℝ) : restrictedMarker true t = fun x =>
    RealMarkerJet.kernel true x ((1 / 2 : ℝ) • realAnchor t) :=
  actual_marker_restricts true t

example (t : ℝ) : restrictedMarker false t = fun x =>
    RealMarkerJet.kernel false x ((1 / 2 : ℝ) • realAnchor t) :=
  actual_marker_restricts false t

-- Ordinary actual output motion is nonzero while its native real carrier is zero.
example (compact : Bool) :
    RealBoundaryResponse.carrier (restrictedMarker compact 0) (realAnchor 0) = ⊥ ∧
    (![1, 0] : Vec) ≠ 0 :=
  ⟨actual_real_carrier_zero compact 0, (ordinary_velocity_nonzero compact).2.1⟩

-- The existing nonzero phase supplier cannot be reused inside the real slice.
example (compact : Bool) :
    responseVector (rotatingState compact 0) = (![0, -Complex.I] : Vec) ∧
    responseVector (rotatingState compact 0) ∉ Set.range complexLabel :=
  ⟨phase_velocity_formula compact, phase_velocity_not_real compact⟩

-- This is the implemented state and successor, including every exact later return.
example (compact : Bool) (t : ℝ) (n : ℕ) :
    (gluedProposal compact (Option Unit)).action
      (((gluedProposal compact (Option Unit)).successor^[n])
        (ActualBoundaryMarker.enrich (rotatingState compact t))) =
        some (KernelJetCarrier.kernel compact 3,
          ((gluedProposal compact (Option Unit)).successor^[n + 1])
            (ActualBoundaryMarker.enrich (rotatingState compact t))) :=
  (same_construction_certificate compact).2.2.2.2 t n

#print axioms complexLabel_smul
#print axioms overlap_real_labels
#print axioms kernel_real_labels
#print axioms realAnchor_norm
#print axioms actual_anchor_real
#print axioms actual_marker_restricts
#print axioms actual_real_carrier_zero
#print axioms real_kernel_nonzero
#print axioms ordinary_velocity_nonzero
#print axioms phase_velocity_formula
#print axioms phase_velocity_not_real
#print axioms same_construction_certificate
