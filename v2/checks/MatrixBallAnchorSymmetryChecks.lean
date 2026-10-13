import Drk.Papers.NoFreeParameters.MatrixBallAnchorSymmetry

open Drk.FPL Drk.FPL.MatrixBallPairReturnAudit Drk.FPL.MatrixBallAnchorSymmetry

example (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z))
    (hreturn : ∀ Z W, kernel true (pairAction u v Z) (pairAction u v W) = kernel true Z W) :
    False := no_compact_return_of_commutes v hcov hreturn

#print axioms symmetry_eq_conjugation
#print axioms symmetry_involutive
#print axioms symmetry_anchor_fixed
#print axioms symmetry_e22_fixed
#print axioms symmetry_smul
#print axioms kernel_symmetry
#print axioms axial_section_fixed
#print axioms symmetryMatrix_action
#print axioms symmetryMatrix_det
#print axioms determinant_phase_fixed
#print axioms pairAction_covariant
#print axioms pairAction_commutes_of_second_fixed
#print axioms pairAction_e22
#print axioms symmetry_pairAction_e22
#print axioms pairAction_e22_zero_of_commutes
#print axioms pairAction_probe_zero_of_commutes
#print axioms probe_kernel_values
#print axioms probe_defect_diagonal
#print axioms probe_interior
#print axioms no_compact_return_of_commutes
#print axioms no_noncompact_return_of_commutes
#print axioms no_interior_return_of_commutes
#print axioms no_equivariant_pair_selection
#print axioms known_pair_not_commuting
