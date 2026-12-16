import Drk.Papers.NoFreeParameters

open Drk.FPL.BoundaryTest Drk.FPL.BallNormalization

-- Same boundary definitions, two distinct horizontal dimensions.
example (a : Horizontal 1 × ℝ) : IsCentral a ↔ a.1 = 0 :=
  central_iff_horizontal_zero a

example (a : Horizontal 2 × ℝ) : IsCentral a ↔ a.1 = 0 :=
  central_iff_horizontal_zero a

example : Module.finrank ℂ (Horizontal 2) ≠ 1 := by
  rw [horizontal_complex_dimension]
  decide

example (v : Horizontal 2) : Complex.I • (Complex.I • v) = -v :=
  phase_square v

-- These are actual interval integrals, not an assumed C4 field.
example : (∫ t : ℝ in 0..1, (2 : ℝ) * t) = 1 := by
  convert normalized_radial_mass 1 using 1
  norm_num

example : (∫ t : ℝ in 0..1, (3 : ℝ) * t ^ 2) = 1 := by
  convert normalized_radial_mass 2 using 1
  norm_num

example : Filter.Tendsto
    (fun R : ℝ => ∫ t : ℝ in 0..(R / (1 + R)), t ^ 2 / (1 - t) ^ 4)
    Filter.atTop Filter.atTop := raw_radial_cutoff_tendsto_atTop 2

#print axioms omega_unitary_invariant
#print axioms bracket_unitary_equivariant
#print axioms vertical_axis_fixed
#print axioms center_preserved_by_bracket_equiv
#print axioms omega_mul_I_self
#print axioms central_iff_horizontal_zero
#print axioms vertical_axis_nonzero
#print axioms phase_square
#print axioms invariant_real_linear_readout_zero
#print axioms horizontal_complex_dimension
#print axioms ch3_center_test
#print axioms normalized_radial_mass
#print axioms cutoffPrimitive_hasDerivAt
#print axioms cutoffPrimitive_at_zero
#print axioms cutoffPrimitive_at_ratio
#print axioms raw_radial_cutoff
#print axioms raw_radial_cutoff_tendsto_atTop
