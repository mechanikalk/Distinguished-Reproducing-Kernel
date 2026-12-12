import Drk.Papers.NoFreeParameters.BoundaryConnections

noncomputable section
open Drk.FPL Drk.FPL.KernelBoundaryResponse Drk.FPL.BoundaryConnections

-- The dimension count is computed for the same canonical kernel in all
-- three dimensions; the calculation itself does not assume CH2.
example : Module.finrank ℂ (horizontal (center 0 1)) = 0 ∧
    Module.finrank ℂ (horizontal (center 1 1)) = 1 ∧
    Module.finrank ℂ (horizontal (center 2 1)) = 2 := by
  exact ⟨horizontal_center_finrank one_ne_zero,
    horizontal_center_finrank one_ne_zero, horizontal_center_finrank one_ne_zero⟩

-- A line fails to exhaust the CH3 candidate's canonical horizontal space.
-- This alone is not declared a defect of its actual DRK whole-state return.
example {ρ : ℝ} (hρ : ρ ≠ 0) {u : Chart 2} (hu : u ≠ 0) :
    horizontal (center 2 ρ) ≠ Submodule.span ℂ {u} := by
  intro hc7
  have hh := dimension_two_of_canonical_c7 hρ hu hc7
  omega

#print axioms generator_preserves_of_return_preserves
#print axioms generator_preserves_of_channel
#print axioms channel_iff_c7
#print axioms horizontal_eq_orthogonal
#print axioms horizontal_center_finrank
#print axioms dimension_two_of_canonical_c7
#print axioms dimension_two_of_canonical_return
#print axioms generated_boundary_finrank
#print axioms generated_boundary_center_finrank
#print axioms dimension_two_of_generated_canonical_c7
