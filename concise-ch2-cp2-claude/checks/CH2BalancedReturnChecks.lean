import Drk.Papers.NoFreeParameters.CH2BalancedReturn

noncomputable section
open Drk.FPL.CH2LieCommutators Drk.FPL.CH2BalancedReturn

-- Compute the same tangent action from the actual brackets, not only H1-H2.
example (u : Tangent) :
    ⁅(-1 / 2 : ℝ) • (⁅X1, Y1⁆ - ⁅X2, Y2⁆), X u⁆ =
      X (balancedGenerator.mulVec u) := by
  rw [← balanced_from_tangent_commutators]
  exact balanced_tangent_action u

-- The balanced mixed point preserves determinant one. A common phase at
-- that same point has determinant -1; half-return alone does not distinguish them.
example : (NormedSpace.exp ((Real.pi / 2) • balancedGenerator)).det = 1 ∧
    (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = -1 := by
  refine ⟨balanced_exp_det _, ?_⟩
  norm_num [Matrix.det_smul]

#print axioms balanced_from_tangent_commutators
#print axioms balanced_mem_tangentLieSpan
#print axioms balanced_tangent_action
#print axioms balanced_square
#print axioms balanced_trace
#print axioms balanced_skew
#print axioms balanced_exp_formula
#print axioms balanced_exp_det
#print axioms balanced_half_return
#print axioms balanced_full_return
#print axioms balanced_commutes_diagonal
