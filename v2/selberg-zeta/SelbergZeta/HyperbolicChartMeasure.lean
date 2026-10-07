import SelbergZeta.QuotientChartL2
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Normed.Group.Bounded

/-! Two-sided comparison of hyperbolic and Euclidean L² measures on compact
charts. The constants are derived from the height function on the compact
set, so they do not require an assumed chart norm equivalence. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane
open scoped NNReal ENNReal

namespace SelbergZeta

theorem compact_withDensity_le_nat {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) (w : X → ℝ≥0) (hw : Continuous w) :
    ∃ N : ℕ, (μ.withDensity (fun x ↦ (w x : ℝ≥0∞))).restrict K ≤
      (N : ℝ≥0∞) • μ.restrict K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_subtype_val.comp hw).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt C
  refine ⟨N, ?_⟩
  rw [restrict_withDensity hK.measurableSet, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hn : (w x : ℝ) ≤ N := (le_abs_self _).trans ((hC x hx).trans hN.le)
  exact_mod_cast hn

theorem hyperbolic_euclideanMeasure_eq :
    (volume : Measure ℂ).comap UpperHalfPlane.coe =
      (volume : Measure ℍ).withDensity
        (fun z ↦ (((⟨z.im, z.im_pos.le⟩ : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
  let y : ℍ → ℝ≥0 := fun z ↦ ⟨z.im, z.im_pos.le⟩
  have hym : Measurable y := (continuous_im.subtype_mk _).measurable
  have hyn (z : ℍ) : y z ≠ 0 := by
    intro h
    have he := congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) h
    exact z.im_ne_zero he
  rw [UpperHalfPlane.volume_def, ← withDensity_mul]
  · have he : (fun z : ℍ ↦ (((1 / y z) ^ 2 : ℝ≥0) : ℝ≥0∞)) *
        (fun z : ℍ ↦ ((y z ^ 2 : ℝ≥0) : ℝ≥0∞)) = 1 := by
      funext z
      simp only [Pi.mul_apply, Pi.one_apply, ← ENNReal.coe_mul]
      norm_cast
      field_simp [hyn z]
    rw [he, withDensity_one]
  · exact (hym.const_div 1 |>.pow_const 2).coe_nnreal_ennreal
  · exact (hym.pow_const 2).coe_nnreal_ennreal

theorem hyperbolic_compact_measure_comparison {K : Set ℍ} (hK : IsCompact K) :
    ∃ N M : ℕ,
      ((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict K ≤
        (N : ℝ≥0∞) • (volume : Measure ℍ).restrict K ∧
      (volume : Measure ℍ).restrict K ≤
        (M : ℝ≥0∞) • ((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict K := by
  let y : ℍ → ℝ≥0 := fun z ↦ ⟨z.im, z.im_pos.le⟩
  have hh : Continuous y := continuous_im.subtype_mk _
  have hyn (z : ℍ) : y z ≠ 0 := by
    intro h
    have he := congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) h
    exact z.im_ne_zero he
  obtain ⟨N, hN⟩ := compact_withDensity_le_nat (volume : Measure ℍ) hK
    (fun z ↦ y z ^ 2) (hh.pow 2)
  obtain ⟨M, hM⟩ := compact_withDensity_le_nat ((volume : Measure ℂ).comap UpperHalfPlane.coe) hK
    (fun z ↦ (1 / y z) ^ 2) ((continuous_const.div₀ hh hyn).pow 2)
  refine ⟨N, M, ?_, hM⟩
  rwa [← hyperbolic_euclideanMeasure_eq] at hN

theorem hyperbolic_euclideanImage_measure (K : Set ℍ) :
    (((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict K).map UpperHalfPlane.coe =
      (volume : Measure ℂ).restrict (UpperHalfPlane.coe '' K) := by
  rw [measurableEmbedding_coe.restrict_comap, measurableEmbedding_coe.map_comap,
    Measure.restrict_restrict measurableEmbedding_coe.measurableSet_range,
    inter_eq_self_of_subset_right (image_subset_range _ _)]

theorem hyperbolic_compact_image_measure_comparison {K : Set ℍ} (hK : IsCompact K) :
    ∃ N M : ℕ,
      (volume : Measure ℂ).restrict (UpperHalfPlane.coe '' K) ≤
        (N : ℝ≥0∞) • ((volume : Measure ℍ).restrict K).map UpperHalfPlane.coe ∧
      ((volume : Measure ℍ).restrict K).map UpperHalfPlane.coe ≤
        (M : ℝ≥0∞) • (volume : Measure ℂ).restrict (UpperHalfPlane.coe '' K) := by
  obtain ⟨N, M, hN, hM⟩ := hyperbolic_compact_measure_comparison hK
  refine ⟨N, M, ?_, ?_⟩
  · simpa only [Measure.map_smul, hyperbolic_euclideanImage_measure] using
      Measure.map_mono hN measurable_coe
  · simpa only [Measure.map_smul, hyperbolic_euclideanImage_measure] using
      Measure.map_mono hM measurable_coe

end SelbergZeta
