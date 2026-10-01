import Drk.Papers.NoFreeParameters.CH2LieCommutators

/-! Audit the defining matrix equations, full Lie generation, and the bridge
to the existing canonical kernel phase action. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.CH2LieCommutators

example (M : Mat) : M ∈ tangentLieSpan ↔ IsSu21 M := by
  rw [tangentLieSpan_eq_su21]
  rfl

example (M : Mat) (hM : IsSu21 M) :
    ∃! r : Fin 8 → ℝ, combination r = M := by
  refine ⟨coordinates M, combination_coordinates M hM, ?_⟩
  intro r hr
  simpa only [coordinates_combination] using congrArg coordinates hr

-- The bracket-derived phase is precisely the generator of the already
-- checked kernel-preserving geometric flow in the CH² chart.
example (v z w : Drk.FPL.KernelBoundaryResponse.Chart 1) (t : ℝ) :
    (⁅Z, X (fun i => v i)⁆ =
      X (fun i => (Drk.FPL.KernelBoundaryResponse.geometricGenerator 1 v) i)) ∧
    Drk.FPL.KernelBoundaryResponse.kernel 3
        (Drk.FPL.KernelBoundaryResponse.geometricFlow 1 t z)
        (Drk.FPL.KernelBoundaryResponse.geometricFlow 1 t w) =
      Drk.FPL.KernelBoundaryResponse.kernel 3 z w :=
  ⟨ad_Z_eq_geometricGenerator v,
    Drk.FPL.KernelBoundaryResponse.kernel_geometricFlow 3 1 t z w⟩

#print axioms tangent_commutator
#print axioms stabilizer_tangent_commutator
#print axioms stabilizer_commutator
#print axioms bracket_X1_Y1
#print axioms bracket_X2_Y2
#print axioms bracket_X1_X2
#print axioms bracket_Y1_Y2
#print axioms bracket_X1_Y2
#print axioms bracket_Y1_X2
#print axioms coordinates_combination
#print axioms combination_isSu21
#print axioms combination_coordinates
#print axioms su21
#print axioms tangent_generators_mem
#print axioms stabilizer_generators_mem
#print axioms isSu21_mem_tangentLieSpan
#print axioms tangent_isSu21
#print axioms tangentLieSpan_eq_su21
#print axioms coordinateEquiv
#print axioms su21_real_dimension
#print axioms Z_from_tangent_commutators
#print axioms Z_central_in_stabilizer
#print axioms Z_tangent_action
#print axioms Q_is_ad_Z
#print axioms ad_Z_eq_geometricGenerator
#print axioms Q_square
#print axioms Q_euler
#print axioms Q_flow_eq_geometricFlow
#print axioms Q_half_return
#print axioms Q_full_return
