import Drk.Papers.NoFreeParameters.CompactCubicWeightedQuarter

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL CompactCubicSections CompactCubicTransport CompactCubicWeightedQuarter
open ActualPhaseCharacter KernelSectionTransport
open QuaternionicPhaseEmbedding (iCircle)

-- All ten coefficients change according to the normalized weights 1-b;
-- this includes constants and the full cubic part.
example : coefficientWeighted (fun _ => 1) =
    ![Complex.I, Complex.I, Complex.I, Complex.I, 1, 1, 1,
      -Complex.I, -Complex.I, -1] := by
  ext i
  fin_cases i <;>
    norm_num [coefficientWeighted, coefficientQuarter, secondDegree, pow_succ]

-- The highest-degree mode has eigenvalue -1 after normalization, rather
-- than the +i eigenvalue used in the earlier unweighted odd-line argument.
example : weightedInput (coordinateEquiv (Pi.single 9 1)) =
    -coordinateEquiv (Pi.single 9 1) := by
  change coordinateEquiv (coefficientWeighted (coordinateEquiv.symm
    (coordinateEquiv (Pi.single 9 1)))) = _
  rw [LinearEquiv.symm_apply_apply, ← map_neg]
  congr 1
  ext i
  fin_cases i <;> norm_num [coefficientWeighted, coefficientQuarter,
    secondDegree, Pi.single_apply, Fin.ext_iff, pow_succ]

-- The weighted inverse is computed on the full carrier and cancels exactly.
example (f : sectionSpace) :
    (-Complex.I) • quarterInput.symm (Complex.I • quarterInput f) = f := by
  simp [map_smul, smul_smul]

-- A concrete determinant-one homogeneous lift exists: lam=i is a cube
-- root giving exactly the same normalized action as every other such lift.
example (f : sectionSpace) :
    ProjectiveKernelTransport.chartPullback true 3
      (IntrinsicDeterminantLine.carrier
        ((Complex.I)⁻¹ • (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose)
        (Complex.I)⁻¹) (f : Vec → ℂ) = (weightedInput f : Vec → ℂ) := by
  apply det_normalized_chartPullback
  rw [IntrinsicDeterminantLine.carrier_det]
  norm_num [Matrix.det_smul, axisEmbedding, QuaternionicPhaseEmbedding.iCircle,
    Matrix.det_fin_two, pow_succ]

-- The full trace obstruction checks both orientations after normalization.
example : LinearMap.trace ℂ sectionSpace weightedInput.toLinearMap -
    LinearMap.trace ℂ sectionSpace weightedInput.symm.toLinearMap = 4 * Complex.I := by
  rw [weightedInput_trace, weightedInput_inverse_trace]
  ring

-- A nonunit constant twist is excluded too; the stronger theorem does not
-- hide a norm-one assumption on the section multiplier.
example (J : sectionSpace ≃ₗ[ℂ] sectionSpace) :
    J.conj ((2 : ℂ) • quarterInput.toLinearMap) ≠
      (1 / 2 : ℂ) • quarterInput.symm.toLinearMap := by
  intro h
  apply no_constant_weight_inverter 2 (by norm_num) J
  simpa only [one_div] using h

#print axioms weightedInput_eq_smul
#print axioms weightedInput_inverse_eq_smul
#print axioms weightedInput_eq_weightedAction
#print axioms det_normalized_chartPullback
#print axioms coefficientWeighted_trace
#print axioms coefficientWeighted_inverse_trace
#print axioms weightedInput_trace
#print axioms weightedInput_inverse_trace
#print axioms CompactCubicWeightedQuarter.no_inverting_conjugator
#print axioms quarterInput_square_trace
#print axioms quarterInput_inverse_square_trace
#print axioms no_constant_weight_inverter
