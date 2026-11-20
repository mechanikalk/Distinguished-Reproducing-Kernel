import Drk.Papers.NoFreeParameters.MatrixBallAnchorTrace

open Drk.FPL Drk.FPL.MatrixBallPairReturnAudit Drk.FPL.MatrixBallAnchorSymmetry
open Drk.FPL.MatrixBallAnchorTrace

example (v Z : Tangent)
    (hcov : ∀ X, pairAction u v (symmetry X) = symmetry (pairAction u v X))
    (htrace : (nativeMatrix v).trace = 0) (hZ : pairAction u v Z ≠ 0) : False :=
  no_covariant_traceless_nonzero_pair v hcov htrace ⟨Z, hZ⟩

#print axioms nativeMatrix_action
#print axioms nativeMatrix_trace
#print axioms offdiagonal_zero_of_commutes
#print axioms pairAction_formula_of_commutes
#print axioms pairAction_zero_of_commutes_trace
#print axioms no_covariant_traceless_nonzero_pair
#print axioms pairMatrix_action
#print axioms diagonalAnchor_fixed
#print axioms diagonalMatrix_trace
#print axioms diagonal_pair_e12
#print axioms diagonal_pair_e12_zero_of_commutes_trace
#print axioms no_diagonal_nonzero_quadratic
