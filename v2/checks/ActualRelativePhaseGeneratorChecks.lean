import Drk.Papers.NoFreeParameters.ActualRelativePhaseGenerator

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL ActualRelativePhaseGenerator GlobalReturnSuccessor
open IntrinsicPhaseSuccessor ProducedBoundaryResponse

variable {compact : Bool} {Index : Type*} {s : State compact Index}

-- The two actual action derivatives are the inputs to the horizontal Levi contraction.
example (hs : GluedAdmitted compact Index s) :
    deriv (fun t : ℝ => (comparison s t).mulVec s.direction) 0 =
      -Complex.I • s.direction ∧
    deriv (fun t : ℝ => (comparison s t).mulVec (Complex.I • s.direction)) 0 =
      s.direction :=
  ⟨(comparison_input_derivative hs).deriv, (comparison_imaginary_input_derivative hs).deriv⟩

-- The relative comparison recovers the existing actual produced phase response.
example (hs : GluedAdmitted compact Index s) :
    deriv (fun t : ℝ => (comparison s t).mulVec (producedAnchor s)) 0 =
      ActualPhaseResponseLine.responseVector s := by
  rw [(comparison_output_derivative hs).deriv, actual_response_is_vertical hs]

-- Its action at the produced anchor agrees with the actual phase-varied successor.
example (hs : GluedAdmitted compact Index s) (t : ℝ) :
    (comparison s t).mulVec (producedAnchor s) =
      producedAnchor (phaseCurve compact Index s t) := by
  rw [comparison_on_output hs, ActualBoundaryScalarReadout.producedAnchor_phaseCurve hs t]

-- Identity at the comparison's base is independent of every indexed content entry.
example (hs : GluedAdmitted compact Index s) : comparison s 0 = 1 :=
  comparison_zero hs

#print axioms comparison_eq_regenerated
#print axioms comparison_on_input
#print axioms comparison_on_output
#print axioms comparison_zero
#print axioms comparison_input_derivative
#print axioms comparison_imaginary_input_derivative
#print axioms comparison_output_derivative
