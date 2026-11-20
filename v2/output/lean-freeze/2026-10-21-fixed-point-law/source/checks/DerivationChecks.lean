import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Drk.Papers.NoFreeParameters.ScalarResponse
import Drk.Papers.DistinguishedReproducingKernel.FixedMeasure

open Filter Topology Drk.DRK.Analytic Drk.FPL.ScalarResponse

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

-- This checks the orientation/conjugation of the Riesz construction on a real line.
example (a : ℝ) : correction (ContinuousLinearMap.id ℝ ℝ) a = a := by
  have hn : normal (ContinuousLinearMap.id ℝ ℝ) = (1 : ℝ) := by
    apply (InnerProductSpace.toDual ℝ ℝ).injective
    apply ContinuousLinearMap.ext
    intro x
    simp only [normal, LinearIsometryEquiv.apply_symm_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply]
    have h1 : inner ℝ (1 : ℝ) (1 : ℝ) = 1 := by simp
    have hx : inner ℝ (1 : ℝ) (x • (1 : ℝ)) = x := by
      rw [inner_smul_right, h1]
      simp
    simpa using hx.symm
  simp [correction, hn]

-- The zero functional gives no nonzero line: nonzero first variation is essential.
example : absorber (0 : ℝ →L[ℝ] ℝ) = ⊥ := by
  simp [absorber, normal]

-- Extra content in the defect's kernel is not ruled out by scalar exactness.
-- This is a response-space calculation, not a purported full DRK model.
private noncomputable def firstResponse : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ

example : (0, 1) ∈ firstResponse.ker ∧ (0, 1) ≠ (0 : ℝ × ℝ) := by
  constructor
  · rfl
  · intro h
    have := congrArg Prod.snd h
    exact one_ne_zero this

#print axioms Presentations.stable_unique
#print axioms Presentations.unequal_limits_exclude_stability
#print axioms Presentations.missing_limit_excludes_stability
#print axioms admitted_has_common_limit
#print axioms transition_has_common_exact_pair
#print axioms unstable_excludes_admission
#print axioms kernel_integrand_integrable
#print axioms integral_returns_kernel
#print axioms generated_kernel_integral
#print axioms normal_represents
#print axioms normal_ne_zero
#print axioms absorber_rank_one
#print axioms kernel_eq_absorber_orthogonal
#print axioms absorber_eq_kernel_orthogonal
#print axioms correction_mem
#print axioms correction_response
#print axioms response_injective_on_absorber
#print axioms unique_correction
#print axioms remainder_in_kernel
#print axioms normal_fixed
#print axioms absorber_preserved

-- Fixed unit mass gives quadratic kernel scaling: scaling the constant kernel
-- from 1 to 2 returns 4, not 2.
example : Drk.DRK.FixedMeasure.convolution
    (MeasureTheory.Measure.dirac ()) (fun _ _ : Unit => (2 : ℂ)) () () = 4 := by
  norm_num [Drk.DRK.FixedMeasure.convolution]

#print axioms Drk.DRK.FixedMeasure.convolution_scale
#print axioms Drk.DRK.FixedMeasure.scale_eq_one_of_same_measure
