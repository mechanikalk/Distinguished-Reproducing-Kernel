import Drk.Papers.DistinguishedReproducingKernel.KernelRepresentation
import Drk.Papers.DistinguishedReproducingKernel.PointMeasureObstruction
import Mathlib.Tactic.FinCases

open Drk.DRK.KernelRepresentation Drk.DRK.PointMeasureObstruction

-- Check the concrete matrix discussed in the report, not just its abstract definition.
example : finiteKernel = !![(2 : ℝ), 1; 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [finiteKernel, Matrix.vecMulVec]

-- The obstruction includes nonnegative point weights, so none supplies a positive measure.
example : ¬ ∃ d : Fin 2 → ℝ,
    (∀ i, 0 ≤ d i) ∧ finiteKernel * Matrix.diagonal d * finiteKernel = finiteKernel := by
  rintro ⟨d, _, hd⟩
  exact no_diagonal_reproduction d hd

#print axioms basis_integrand_integrable
#print axioms basis_integral_returns_kernel
#print axioms basis_independent
#print axioms exists_counting_representation
#print axioms generated_counting_representation
#print axioms finiteKernel_posDef
#print axioms no_diagonal_reproduction
