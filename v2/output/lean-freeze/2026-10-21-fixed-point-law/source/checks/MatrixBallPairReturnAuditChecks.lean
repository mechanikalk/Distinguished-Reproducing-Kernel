import Drk.Papers.NoFreeParameters.MatrixBallPairReturnAudit

noncomputable section
open Matrix Drk.FPL.MatrixBallPairReturnAudit

#print axioms displacement_commutator
#print axioms double_commutator_tangent
#print axioms pair_blocks
#print axioms pairAction_eq_left
#print axioms J_square
#print axioms J_skew
#print axioms J_unitary
#print axioms J_det
#print axioms return_square
#print axioms return_pair
#print axioms pair_regeneration
#print axioms gram_return
#print axioms exact_kernel_return
#print axioms carrierMatrix_action
#print axioms carrier_dimension
#print axioms carrier_square
#print axioms carrier_skew
#print axioms carrier_unitary
#print axioms carrier_trace
#print axioms carrier_det

-- A direction outside the displayed pair's column is active. The native
-- tangent action does not have image contained in the span of E11 and E21.
example : pairAction u v (!![0, 1; 0, 0] : Tangent) = !![0, 0; 0, -1] := by
  rw [pairAction_eq_left]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]

example : pairAction u v (!![0, 1; 0, 0] : Tangent) ≠ 0 := by
  intro h
  have he := congrArg (fun X : Tangent => X 1 1) h
  norm_num [pairAction_eq_left, J, Matrix.mul_apply, Fin.sum_univ_two] at he

-- Test the two distinct kernels on a full-rank interior matrix. They agree
-- on the origin normalization but retain their different compact signs.
example : kernel true (!![1/2, 0; 0, 1/2] : Tangent)
    (!![1/2, 0; 0, 1/2] : Tangent) = (25/16 : ℂ) ^ 4 := by
  norm_num [kernel, Matrix.det_fin_two, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two, map_ofNat]

example : kernel false (!![1/2, 0; 0, 1/2] : Tangent)
    (!![1/2, 0; 0, 1/2] : Tangent) = (16/9 : ℂ) ^ 4 := by
  norm_num [kernel, Matrix.det_fin_two, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two, map_ofNat]

-- Pair regeneration concerns the same whole tangent action, not only the
-- values at its two generating displacements.
example (X : Tangent) : pairAction (-v) u X = pairAction u v X := by
  simpa only [return_pair.1, return_pair.2] using pair_regeneration X

end
