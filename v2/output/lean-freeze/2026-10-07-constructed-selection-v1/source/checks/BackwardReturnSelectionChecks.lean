import Drk.Papers.NoFreeParameters.BackwardReturnSelection

open Drk.FPL Drk.FPL.KernelJetCarrier Drk.FPL.BackwardReturnSelection

-- The existing balanced CH2 branch supplies a nontrivial exact return.
example (compact : Bool) (z w : Fin 2 → ℂ) :
    kernel compact 3 ((twoTerm CH2BalancedReturn.balancedGenerator 0 1).mulVec z)
      ((twoTerm CH2BalancedReturn.balancedGenerator 0 1).mulVec w) =
        kernel compact 3 z w := by
  apply KernelSectionTransport.kernel_unitary_invariant
  apply (twoTerm_unitary_iff_quadratic _ CH2BalancedReturn.balanced_skew (by norm_num)).mpr
  simpa using CH2BalancedReturn.balanced_square

-- In any higher dimension the specified nonzero bracket return fails,
-- without assuming a quadratic or a determinant formula.
example (compact : Bool) (u v : Fin 3 → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0) :
    ∃ z w, ‖z‖ < (1 / 100 : ℝ) ∧ ‖w‖ < (1 / 100 : ℝ) ∧
      kernel compact 4
        ((twoTerm (CommutatorSelection.tangentGenerator u v) 0 1).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) 0 1).mulVec w) ≠
          kernel compact 4 z w :=
  higher_dimension_local_kernel_defect compact 0 u v hne (by norm_num) _ (by norm_num)

-- Nontriviality matters: b=0 is an exact identity return in every dimension.
example (q : Matrix (Fin 5) (Fin 5) ℂ) : twoTerm q 1 0 = 1 := by
  simp [twoTerm]

-- If the response is zero, b≠0 alone does not give a nontrivial return.
example : twoTerm (0 : Matrix (Fin 5) (Fin 5) ℂ) 1 1 = 1 := by
  simp [twoTerm]

#print axioms twoTerm_jet
#print axioms matrix_of_jet_return
#print axioms gram_identity
#print axioms quadratic_of_twoTerm_unitary
#print axioms twoTerm_unitary_iff_quadratic
#print axioms coefficient_ne_zero
#print axioms dimension_two_of_twoTerm_unitary
#print axioms quadratic_of_local_kernel_return
#print axioms jet_quadratic_of_local_kernel_return
#print axioms dimension_two_of_local_kernel_return
#print axioms dimension_two_of_kernel_and_jet_return
#print axioms higher_dimension_kernel_defect
#print axioms higher_dimension_local_kernel_defect
