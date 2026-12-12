import Drk.Papers.NoFreeParameters.QuaternionicEndpointMeasure

noncomputable section
open Drk.FPL.QuaternionicEndpointMeasure MeasureTheory Set

-- The radial variable is D=1-r^2, so the origin and boundary ends differ.
example : radialDensity 1 (1 / 4) = 3 := by
  rw [degree_one_density]
  norm_num

-- Neither a nonzero constant coefficient nor a positive normalization cures
-- the actual logarithmic divergence.
example (v : ℝ) (hv : v ≠ 0) :
    ¬ IntegrableOn (fun x => v^2 * radialDensity 1 x) (Ioo (0 : ℝ) 1) :=
  degree_one_scaled_not_integrable _ (pow_ne_zero _ hv)

-- A zero coefficient contributes zero energy and is not excluded.
example : IntegrableOn (fun x => 0 * radialDensity 1 x) (Ioo (0 : ℝ) 1) := by
  simp

-- Degree two is the first interior degree in the cited model and passes
-- this radial integrability test.
example : IntegrableOn (radialDensity 2) (Ioo (0 : ℝ) 1) := degree_two_integrable

#print axioms degree_one_density
#print axioms degree_one_not_integrable
#print axioms degree_one_scaled_not_integrable
#print axioms degree_two_integrable
