import Drk.Papers.NoFreeParameters.ProducedPhaseCharacter

set_option backward.isDefEq.respectTransparency false
open Drk.FPL ProducedPhaseCharacter GlobalReturnSuccessor IntrinsicPhaseSuccessor

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : ActualPhaseCharacter.TransportGroup) :
    multiplier s U = ActualPhaseCharacter.character U := character_from_produced U hs

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t : ℝ => decodedPhase (phaseCurve compact Index s t))
      (Complex.I * decodedPhase s) 0 ∧ Complex.I * decodedPhase s ≠ 0 :=
  ⟨decodedPhase_derivative hs, decodedPhase_derivative_nonzero hs⟩

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    decodedPhase (((gluedProposal compact Index).successor^[m]) s) = decodedPhase s :=
  decodedPhase_iterate hs m

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (χ : ActualPhaseCharacter.TransportGroup →* ℂ)
    (hχ : ∀ U : ActualPhaseCharacter.TransportGroup,
      decodedPhase (ActualSuccessorCovariance.transportState compact Index U s) =
      χ U * decodedPhase s) : χ = ActualPhaseCharacter.character := character_unique χ hs hχ

#print axioms decodedPhase_eq
#print axioms decodedPhase_nonzero
#print axioms decodedPhase_transport
#print axioms multiplier_eq_det
#print axioms multiplier_one
#print axioms multiplier_mul
#print axioms multiplier_unique
#print axioms decodedPhase_iterate
#print axioms decodedPhase_transported_iterate
#print axioms decodedPhase_phaseCurve
#print axioms decodedPhase_derivative
#print axioms decodedPhase_derivative_nonzero
#print axioms return_and_frame_determinants
#print axioms character_from_produced
#print axioms character_unique
#print axioms realized_decoded_phase
#print axioms realized_decoded_phase_transport
