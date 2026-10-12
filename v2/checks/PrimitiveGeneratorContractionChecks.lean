import Drk.Papers.NoFreeParameters.PrimitiveGeneratorContraction

noncomputable section
open Matrix Drk.FPL.PrimitiveGeneratorContraction

private def verticalLift : ℝ →ₗ[ℝ] (Fin 1 → ℝ) :=
  LinearMap.pi fun _ => LinearMap.id

private def planeBracket : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  (Matrix.toBilin' (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)).compr₂ verticalLift

private def planeRotation : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

-- The contraction sums both orthonormal horizontal directions, retaining sign.
example : contraction planeBracket planeRotation = ![2] := by
  ext i
  fin_cases i
  norm_num [contraction, planeBracket, planeRotation, verticalLift,
    Matrix.toBilin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example : contraction planeBracket (-planeRotation) = ![-2] := by
  ext i
  fin_cases i
  norm_num [contraction, planeBracket, planeRotation, verticalLift,
    Matrix.toBilin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- The full orthogonal basis may reverse orientation; the contraction is unchanged.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    (∑ i, planeBracket (A.mulVec (Pi.single i 1))
      (planeRotation.mulVec (A.mulVec (Pi.single i 1)))) =
        contraction planeBracket planeRotation := by
  intro A
  apply orthogonal_basis_independent
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]

-- A vanished horizontal carrier has zero contraction; nonvanishing is not automatic.
example (beta : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (Q : Matrix (Fin 0) (Fin 0) ℝ) : contraction beta Q = 0 := by
  simp [contraction]

-- The same bracket operator preserves the nonconstant real Gram kernel.
-- Its exact-return law now supplies nonvanishing, with no nonzero generator
-- or primitive-contraction premise.
example : contraction planeBracket
    (bracketOperator planeBracket (LinearMap.proj (0 : Fin 1))) ≠ 0 := by
  have hoperator : bracketOperator planeBracket (LinearMap.proj (0 : Fin 1)) =
      planeRotation := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [bracketOperator, scalarMatrix, planeBracket, planeRotation,
        verticalLift, LinearMap.BilinForm.toMatrix'_apply]
  apply contraction_nonzero_of_kernel_return planeBracket (LinearMap.proj 0)
    (fun x y => x ⬝ᵥ y)
  · refine ⟨![1, 0], ![1, 0], ?_⟩
    norm_num [dotProduct, Fin.sum_univ_two]
  · intro x y
    rw [hoperator]
    simp [planeRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

#print axioms contraction_mem_primitiveLayer
#print axioms bracketOperator_pairing
#print axioms pairing_contraction_trace
#print axioms contraction_change_coordinates
#print axioms orthogonal_basis_independent
#print axioms contraction_transport
#print axioms contraction_transport_between
#print axioms contraction_transport_of_intertwining
#print axioms contraction_fixed
#print axioms contraction_transport_family
#print axioms contraction_fixed_of_full_input
#print axioms contraction_fixed_of_boundary_descent
#print axioms contraction_nonzero_of_trace
#print axioms pairing_contraction_energy
#print axioms contraction_nonzero_of_bracketOperator
#print axioms contraction_nonzero_of_kernel_return
