import SelbergZeta.QuotientChartEnergy
import SelbergZeta.QuotientSmoothCore

/-! Every smooth automorphic function belongs to the quotient energy core
on a relatively compact domain. This supplies admissible periodized tests
without imposing a support restriction to the interior of that domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff

namespace SelbergZeta

theorem continuous_memLp_relativelyCompact {D : Set ℍ} (hD : IsCompact (closure D))
    {f : ℍ → ℂ} (hf : Continuous f) : MemLp f 2 (volume.restrict D) := by
  letI : IsFiniteMeasure (volume.restrict (closure D)) := ⟨by simpa using hD.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hD.bddAbove_image hf.norm.continuousOn
  have hm : MemLp f 2 (volume.restrict (closure D)) := MemLp.of_bound hf.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with z hz
    exact hC (mem_image_of_mem _ hz))
  exact hm.mono_measure (Measure.restrict_mono_set volume subset_closure)

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))

theorem smooth_quotient_mem_core {D : Set ℍ} (hD : IsCompact (closure D))
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates (G := Γ) q) {w : ℂ | 0 < w.im}) :
    q ∈ quotientSmoothCore (G := Γ) D := by
  have hct : Continuous (fun z : ℍ ↦ q (Quotient.mk _ z)) := by
    simpa only [quotientLiftCoordinates, UpperHalfPlane.ofComplex_apply, Function.comp_def] using
      hq.continuousOn.comp_continuous continuous_coe (fun z ↦ z.im_pos)
  have hqm : Measurable q := measurable_from_quotient.mpr hct.measurable
  refine ⟨hq, ?_, ?_, ?_⟩
  · rw [orbitMeasure, memLp_map_measure_iff hqm.aestronglyMeasurable
      measurable_quotient_mk''.aemeasurable]
    exact continuous_memLp_relativelyCompact hD hct
  · exact continuous_memLp_relativelyCompact hD
      ((quotientHyperbolicDifferential_continuous Γ q hq).clm_apply continuous_const)
  · exact continuous_memLp_relativelyCompact hD
      ((quotientHyperbolicDifferential_continuous Γ q hq).clm_apply continuous_const)

def quotientCompactPeriodizedTest [ProperlyDiscontinuousSMul Γ ℍ]
    {D : Set ℍ} (hD : IsCompact (closure D))
    (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ range UpperHalfPlane.coe) : quotientSmoothCore (G := Γ) D :=
  ⟨smoothAutomorphicPeriodization (G := Γ) f, smooth_quotient_mem_core Γ hD _
    (smoothAutomorphicPeriodization_contDiff (subgroup_action_contDiff Γ) hf hc hs)⟩

end SelbergZeta
