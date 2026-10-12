import Drk.Papers.NoFreeParameters.ActualGeneratorSector

open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open PhaseSectionCalculation RecursivePhaseWitness ActualPhaseResponseLine
open ProducedBoundaryResponse ActualGeneratorSector

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

-- For either kernel sign, a nonzero horizontal quarter-return vector gives
-- zero real pairing with a phase response whose contact coordinate is one.
example (compact : Bool) :
    (sharedReturn (phaseSeed compact 1).phase (phaseSeed compact 1).direction).mulVec
        (producedAnchor (phaseSeed compact 1)) ≠ 0 ∧
    realPairing
      ((sharedReturn (phaseSeed compact 1).phase (phaseSeed compact 1).direction).mulVec
        (producedAnchor (phaseSeed compact 1))) (responseVector (phaseSeed compact 1)) = 0 ∧
    contact (producedAnchor (phaseSeed compact 1)) (responseVector (phaseSeed compact 1)) = 1 :=
  ⟨actual_return_output_nonzero (seed_admitted compact),
    actual_return_output_pairing_phase_zero (seed_admitted compact),
    (actual_contact_response (seed_admitted compact)).1⟩

-- The direct Qu pairing vanishes on every tangent at the actual output.
example (compact : Bool) (v : Vec)
    (hv : SphereTangent (producedAnchor (phaseSeed compact 1)) v) :
    realPairing
      ((sharedReturn (phaseSeed compact 1).phase (phaseSeed compact 1).direction).mulVec
        (phaseSeed compact 1).direction) v = 0 :=
  actual_return_input_pairing_tangent_zero (phaseSeed compact 1) hv

#print axioms actual_return_on_input
#print axioms actual_return_on_output
#print axioms actual_return_output_horizontal
#print axioms actual_return_output_nonzero
#print axioms actual_return_output_pairing_phase_zero
#print axioms actual_return_input_pairing_tangent_zero
#print axioms actual_return_input_pairing_phase_zero
