import Drk.Papers.NoFreeParameters.ActualPrimitiveContraction

set_option backward.isDefEq.respectTransparency false

open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open PhaseSectionCalculation RecursivePhaseWitness ActualPhaseResponseLine
open ProducedBoundaryResponse ActualPrimitiveContraction ActualBoundaryScalarReadout

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

-- For each signed kernel, the derivative-defined contraction is genuinely
-- primitive and its own scalar readout detects the actual phase variation.
example (compact : Bool) :
    primitiveVector (phaseSeed compact 1) ≠ 0 ∧
    primitiveVector (phaseSeed compact 1) ∈
      BoundaryLeviLayer.generatedLayer (producedAnchor (phaseSeed compact 1)) ∧
    scalarReadout (phaseSeed compact 1) (responseVector (phaseSeed compact 1)) = 4 :=
  ⟨primitiveVector_nonzero (seed_admitted compact),
    primitiveVector_mem (seed_admitted compact), scalarReadout_response (seed_admitted compact)⟩

-- Descent is to the produced boundary point, not equality of whole inputs.
example {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (hq : producedAnchor s = producedAnchor t) :
    primitiveVector s = primitiveVector t ∧ scalarReadout s = scalarReadout t :=
  ⟨primitiveVector_descends hs ht hq, scalarReadout_descends hs ht hq⟩

-- The differential is read from the maintained degree-three section, not
-- obtained by changing its normalization.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec} {curve : ℝ → Vec}
    (hbase : curve 0 = producedAnchor s) (hc : HasDerivAt curve v 0) :
    HasDerivAt (fun t => (KernelJetCarrier.kernel compact 3
      ((1 / 2 : ℂ) • producedAnchor s) ((1 / 2 : ℂ) • curve t)).im)
      ((scalarVelocity compact / 4) * scalarReadout s v) 0 :=
  marker_derivative_from_primitive hs hbase hc

#print axioms velocity_on_input
#print axioms velocity_on_imaginary_input
#print axioms primitiveVector_formula
#print axioms primitiveVector_eq_response
#print axioms primitiveVector_mem
#print axioms primitiveVector_nonzero
#print axioms primitive_span_eq_layer
#print axioms scalarReadout_formula
#print axioms scalarReadout_response
#print axioms scalarReadout_zero_iff_horizontal
#print axioms primitiveVector_descends
#print axioms scalarReadout_descends
#print axioms primitiveVector_transport
#print axioms primitiveVector_fixed_of_boundary_fixed
#print axioms primitive_line_preserved
#print axioms scalarReadout_transport
#print axioms marker_derivative_from_primitive
