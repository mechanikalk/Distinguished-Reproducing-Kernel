import Drk.Papers.NoFreeParameters.BracketCovectorTransport

noncomputable section
open Matrix Drk.FPL.PrimitiveGeneratorContraction Drk.FPL.BracketCovectorTransport

private def verticalLift : ℝ →ₗ[ℝ] (Fin 1 → ℝ) :=
  LinearMap.pi fun _ => LinearMap.id

private def planeBracket : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  (Matrix.toBilin' (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)).compr₂ verticalLift

private def reflection : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

private def verticalFlip : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := -LinearMap.id

private def phaseCovector : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0

-- Orientation reversal transports BOTH the vertical response and covector.
example :
    contraction planeBracket (bracketOperator planeBracket (-phaseCovector)) =
      verticalFlip (contraction planeBracket (bracketOperator planeBracket phaseCovector)) := by
  apply contraction_covariant planeBracket reflection verticalFlip
    phaseCovector (-phaseCovector)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflection, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x y
    ext i
    fin_cases i
    simp [planeBracket, verticalLift, verticalFlip, reflection, Matrix.toBilin'_apply,
      dotProduct, Fin.sum_univ_two]
    ring
  · intro v
    simp [verticalFlip, phaseCovector]

-- The resulting contraction is nonzero despite that orientation reversal.
example : contraction planeBracket (bracketOperator planeBracket phaseCovector) = ![2] := by
  ext i
  fin_cases i
  norm_num [contraction, bracketOperator, scalarMatrix, planeBracket, verticalLift,
    phaseCovector, Matrix.toBilin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, LinearMap.BilinForm.toMatrix'_apply]

-- Covariance does NOT make the original scalar covector invariant.
example : ∃ v, phaseCovector (verticalFlip v) ≠ phaseCovector v := by
  refine ⟨![1], ?_⟩
  norm_num [phaseCovector, verticalFlip]

#print axioms scalarMatrix_congruence
#print axioms bracketOperator_intertwines
#print axioms contraction_covariant
#print axioms contraction_fixed_of_covector_fixed
