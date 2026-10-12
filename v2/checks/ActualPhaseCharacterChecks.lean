import Drk.Papers.NoFreeParameters.ActualPhaseCharacter

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Drk.FPL
open ActualPhaseCharacter

example (ζ : unitary ℂ) : character (axisEmbedding ζ) = (ζ : ℂ) :=
  character_axisEmbedding ζ

example (compact : Bool) (Index : Type*) (δ : ℂ) (r : Index → ℂ) (t : ℝ) :
    ActualSuccessorCovariance.transportState compact Index
      (axisEmbedding (realPhase t))
      (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r) =
    IntrinsicPhaseSuccessor.phaseCurve compact Index
      (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r) t :=
  axis_transport_eq_phaseCurve compact Index δ r t

example : HasDerivAt (fun t : ℝ => character (axisEmbedding (realPhase t)))
    Complex.I 0 ∧ Complex.I ≠ 0 :=
  ⟨character_derivative, Complex.I_ne_zero⟩

example {compact : Bool} {Index : Type*}
    {s : GlobalReturnSuccessor.State compact Index}
    (hs : IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (t : ℝ) :
    (ActualRelativePhaseGenerator.comparison s t).det = 1 :=
  comparison_det_one hs t

example (ζ : unitary ℂ) (hζ : ζ ≠ 1) :
    (balancedCircle ζ).det = 1 ∧
      (axisEmbedding ζ : Matrix (Fin 2) (Fin 2) ℂ) ≠ balancedCircle ζ :=
  ⟨balancedCircle_det ζ, axis_ne_balancedCircle ζ hζ⟩

#print axioms ActualPhaseCharacter.balancedCircle_det
#print axioms ActualPhaseCharacter.axis_ne_balancedCircle
#print axioms ActualPhaseCharacter.character_axisEmbedding
#print axioms ActualPhaseCharacter.transported_phase
#print axioms ActualPhaseCharacter.axis_transport
#print axioms ActualPhaseCharacter.axis_transport_eq_phaseCurve
#print axioms ActualPhaseCharacter.character_realPhase
#print axioms ActualPhaseCharacter.character_derivative
#print axioms ActualPhaseCharacter.actual_comparison_output_weight
#print axioms ActualPhaseCharacter.comparison_det_one
