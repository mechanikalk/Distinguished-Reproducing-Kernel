import Drk.Papers.NoFreeParameters.ScalarBracketPinning

noncomputable section
open Matrix Drk.FPL.PrimitiveGeneratorContraction Drk.FPL.ScalarBracketPinning

private def verticalLift : ℝ →ₗ[ℝ] (Fin 1 → ℝ) :=
  LinearMap.pi fun _ => LinearMap.id

private def planeBracket : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  (Matrix.toBilin' (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)).compr₂ verticalLift

private def rotation : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private def phaseCovector : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0

-- A real orthogonal rotation preserves the selected scalar bracket, so the
-- new supplier fixes its contraction without an assumed operator equation.
example : (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    (contraction planeBracket (bracketOperator planeBracket phaseCovector)) =
    contraction planeBracket (bracketOperator planeBracket phaseCovector) := by
  apply contraction_fixed_of_scalar_bracket planeBracket rotation
    (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) phaseCovector
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x y
    ext i
    fin_cases i
    simp [planeBracket, verticalLift, rotation, Matrix.toBilin'_apply,
      dotProduct, Fin.sum_univ_two]
    ring
  · intro x y
    simp [planeBracket, verticalLift, rotation, phaseCovector,
      Matrix.toBilin'_apply, dotProduct, Fin.sum_univ_two]
    ring

-- An orthogonal reflection fails the selected scalar test. Preserving the
-- metric alone cannot be substituted for the evaluated hscalar obligation.
example : ¬ (∀ x y : Fin 2 → ℝ,
    phaseCovector (planeBracket ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec x)
      ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec y)) =
    phaseCovector (planeBracket x y)) := by
  intro h
  have hw := h ![1, 0] ![0, 1]
  norm_num [planeBracket, verticalLift, phaseCovector, Matrix.toBilin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hw

#print axioms covector_fixed_of_scalar_bracket
#print axioms bracketOperator_intertwines_of_scalar_bracket
#print axioms contraction_fixed_of_scalar_bracket
#print axioms no_nonzero_pinned_scalar_bracket
