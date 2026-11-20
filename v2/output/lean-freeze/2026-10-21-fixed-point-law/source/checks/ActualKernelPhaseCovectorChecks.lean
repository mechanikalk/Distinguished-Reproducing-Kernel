import Drk.Papers.NoFreeParameters.ActualKernelPhaseCovector

set_option backward.isDefEq.respectTransparency false
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ProducedBoundaryResponse ActualPhaseResponseLine ActualPrimitiveContraction
open ActualBoundaryScalarReadout ActualKernelPhaseCovector
open PhaseSectionCalculation RecursivePhaseWitness

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

-- Each sign of the maintained kernel has its own calculated phase coefficient.
example : actualPhaseCovector (phaseSeed false 1)
    (responseVector (phaseSeed false 1)) = 1 :=
  phaseCovector_response (seed_admitted false)

example : actualPhaseCovector (phaseSeed true 1)
    (responseVector (phaseSeed true 1)) = 3 / 5 :=
  phaseCovector_response (seed_admitted true)

-- The regular marker's logarithm is genuinely differentiable at the input phase.
example (compact : Bool) :
    HasDerivAt (fun t => (Complex.log (variedValue (phaseSeed compact 1) t)).im)
      (if compact then (-3 / 5 : ℝ) else -1) 0 :=
  varied_log_phase_derivative (seed_admitted compact)

-- Exact preservation of the SAME bare scalar kernel suffices for pinning;
-- no quaternionic/octonionic candidate transport is silently supplied.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor s) (v : Vec) :
    scalarReadout s (U v) = scalarReadout s v :=
  scalarReadout_fixed_of_kernel hs U hkernel hq v

#print axioms actualPhaseCovector_eq
#print axioms phaseCovector_from_primitive
#print axioms phaseCovector_response
#print axioms phaseCovector_response_nonzero
#print axioms phaseCovector_zero_iff_scalarReadout
#print axioms phaseCovector_zero_iff_horizontal
#print axioms markerPhaseCovector_transport
#print axioms actualPhaseCovector_fixed
#print axioms scalarReadout_fixed_of_kernel
#print axioms variedValue_zero_in_slitPlane
#print axioms varied_log_phase_derivative
#print axioms label_log_phase_derivative
#print axioms phaseCurve_from_character
