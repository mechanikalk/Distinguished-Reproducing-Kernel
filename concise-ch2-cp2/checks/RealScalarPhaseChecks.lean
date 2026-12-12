import Drk.Papers.NoFreeParameters.RealScalarPhase

noncomputable section
open Drk.FPL RealScalarPhase Filter Topology

-- Both real unit phases are admitted by the calculation and are stationary.
example :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 ∧
    HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 0 :=
  ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

-- A nonzero section can be carried by the stationary real phase without
-- producing a nonzero phase derivative.
example : HasDerivAt (fun _ : ℝ => (1 : ℝ) • (2 : ℝ)) 0 0 := by
  apply section_curve_hasDerivAt_zero (by norm_num : (2 : ℝ) ≠ 0)
    (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  exact Filter.Eventually.of_forall (by intro t; simp)

-- A varying non-unit real multiplier escapes the hypothesis, as intended.
example : HasDerivAt (fun t : ℝ => (1 + t) • (2 : ℝ)) 2 0 := by
  have h : HasDerivAt (fun t : ℝ => 1 + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add 1
  simpa using h.smul_const (2 : ℝ)

#print axioms unit_phase_derivative_zero
#print axioms square_eq_one_of_section_norm
#print axioms scalar_derivative_zero_of_section_norm
#print axioms section_curve_hasDerivAt_zero
#print axioms no_nonzero_scalar_section_response
