import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Drk.Papers.DistinguishedReproducingKernel.FixedMeasure

open Filter Topology Drk.DRK.Analytic

-- The presentation test detects ambiguity even though each presentation converges.
private def conflicting : Presentations Unit ℝ ℕ where
  presentation _ := Bool
  nonempty _ := ⟨false⟩
  value _ p _ := if p then 1 else 0

example : ¬ ∃ y, conflicting.StableAt atTop () y := by
  apply conflicting.unequal_limits_exclude_stability atTop false true
      (x := 0) (y := 1)
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact zero_ne_one

#print axioms Presentations.stable_unique
#print axioms Presentations.unequal_limits_exclude_stability
#print axioms Presentations.missing_limit_excludes_stability
#print axioms admitted_has_common_limit
#print axioms transition_has_common_exact_pair
#print axioms unstable_excludes_admission
#print axioms kernel_integrand_integrable
#print axioms integral_returns_kernel
#print axioms generated_kernel_integral
-- Fixed unit mass gives quadratic kernel scaling: scaling the constant kernel
-- from 1 to 2 returns 4, not 2.
example : Drk.DRK.FixedMeasure.convolution
    (MeasureTheory.Measure.dirac ()) (fun _ _ : Unit => (2 : ℂ)) () () = 4 := by
  norm_num [Drk.DRK.FixedMeasure.convolution]

#print axioms Drk.DRK.FixedMeasure.convolution_scale
#print axioms Drk.DRK.FixedMeasure.scale_eq_one_of_same_measure
