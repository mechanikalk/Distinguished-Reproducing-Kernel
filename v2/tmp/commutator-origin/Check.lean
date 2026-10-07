import Drk.Papers.NoFreeParameters.CH2LieCommutators

noncomputable section
open Drk.FPL.CH2LieCommutators

-- The balanced generator is already obtained by taking the difference
-- of the two existing diagonal tangent commutators.
theorem balanced_from_existing_commutators :
    H1 - H2 = (-1 / 2 : ℝ) • (⁅X1, Y1⁆ - ⁅X2, Y2⁆) := by
  rw [bracket_X1_Y1, bracket_X2_Y2, ← smul_sub, smul_smul]
  norm_num

theorem balanced_tangent_action (u : Tangent) :
    ⁅H1 - H2, X u⁆ = X ![Complex.I * u 0, -(Complex.I * u 1)] := by
  ch2_matrix_calc

-- The existing common-phase generator also has an exact Euler half-return.
#check Q_half_return

#print axioms balanced_from_existing_commutators
#print axioms balanced_tangent_action
#print axioms Q_half_return
