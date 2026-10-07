import SelbergZeta.HyperbolicChartMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Continuous conversion of compact-chart hyperbolic L² functions to
Euclidean L² functions, extended by zero outside the chart. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane
open scoped ENNReal

namespace SelbergZeta

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}

def zeroExtendL2Linear (hS : MeasurableSet S) : Lp ℂ 2 (μ.restrict S) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := ((memLp_indicator_iff_restrict hS).mpr (Lp.memLp u)).toLp (S.indicator u)
  map_add' u v := by
    apply Lp.ext
    have he := (ae_eq_restrict_iff_indicator_ae_eq hS).mp (Lp.coeFn_add u v)
    filter_upwards [((memLp_indicator_iff_restrict hS).mpr (Lp.memLp (u + v))).coeFn_toLp,
      ((memLp_indicator_iff_restrict hS).mpr (Lp.memLp u)).coeFn_toLp,
      ((memLp_indicator_iff_restrict hS).mpr (Lp.memLp v)).coeFn_toLp,
      Lp.coeFn_add
        (((memLp_indicator_iff_restrict hS).mpr (Lp.memLp u)).toLp (S.indicator u))
        (((memLp_indicator_iff_restrict hS).mpr (Lp.memLp v)).toLp (S.indicator v)), he]
      with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₄, Pi.add_apply, h₂, h₃, h₅]
    by_cases hx : x ∈ S <;> simp [hx]
  map_smul' c u := by
    apply Lp.ext
    have he := (ae_eq_restrict_iff_indicator_ae_eq hS).mp (Lp.coeFn_smul c u)
    filter_upwards [((memLp_indicator_iff_restrict hS).mpr (Lp.memLp (c • u))).coeFn_toLp,
      ((memLp_indicator_iff_restrict hS).mpr (Lp.memLp u)).coeFn_toLp,
      Lp.coeFn_smul c (((memLp_indicator_iff_restrict hS).mpr (Lp.memLp u)).toLp (S.indicator u)), he]
      with x h₁ h₂ h₃ h₄
    simp only [h₁, h₃, Pi.smul_apply, h₂, h₄, RingHom.id_apply]
    by_cases hx : x ∈ S <;> simp [hx]

def zeroExtendL2 (hS : MeasurableSet S) : Lp ℂ 2 (μ.restrict S) →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap := zeroExtendL2Linear hS
  norm_map' u := by
    change ‖((memLp_indicator_iff_restrict hS).mpr (Lp.memLp u)).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hS, Lp.norm_def]

theorem zeroExtendL2_ae (hS : MeasurableSet S) (u : Lp ℂ 2 (μ.restrict S)) :
    zeroExtendL2 hS u =ᵐ[μ] S.indicator u :=
  ((memLp_indicator_iff_restrict hS).mpr (Lp.memLp u)).coeFn_toLp

theorem upperHalfPlane_ofComplex_measurable : Measurable UpperHalfPlane.ofComplex := by
  classical
  apply measurableEmbedding_coe.measurable_comp_iff.mp
  have he : UpperHalfPlane.coe ∘ UpperHalfPlane.ofComplex =
      {w : ℂ | 0 < w.im}.piecewise id
        (fun _ ↦ ((Classical.choice (inferInstance : Nonempty ℍ) : ℍ) : ℂ)) := by
    funext w
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_eq_ite]
    split_ifs with hw
    · simp [Set.piecewise, hw]
    · simp [Set.piecewise, hw]
  rw [he]
  exact measurable_id.piecewise isOpen_upperHalfPlaneSet.measurableSet measurable_const

theorem upperHalfPlane_ofComplex_measurePreserving (μ : Measure ℍ) :
    MeasurePreserving UpperHalfPlane.ofComplex (μ.map UpperHalfPlane.coe) μ := by
  refine ⟨upperHalfPlane_ofComplex_measurable, ?_⟩
  rw [Measure.map_map upperHalfPlane_ofComplex_measurable measurable_coe]
  have he : UpperHalfPlane.ofComplex ∘ UpperHalfPlane.coe = id := by
    funext z
    exact UpperHalfPlane.ofComplex_apply z
  rw [he, Measure.map_id]

def hyperbolicChartToEuclidean {K : Set ℍ} (hK : IsCompact K) :
    Lp ℂ 2 ((volume : Measure ℍ).restrict K) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (zeroExtendL2 (hK.image continuous_coe).measurableSet).toContinuousLinearMap.comp
    ((dominatedL2 (hyperbolic_compact_image_measure_comparison hK).choose_spec.choose_spec.1).comp
      (Lp.compMeasurePreservingₗᵢ ℂ UpperHalfPlane.ofComplex
        (upperHalfPlane_ofComplex_measurePreserving (volume.restrict K))).toContinuousLinearMap)

theorem hyperbolicChartToEuclidean_ae {K : Set ℍ} (hK : IsCompact K)
    (u : Lp ℂ 2 ((volume : Measure ℍ).restrict K)) :
    hyperbolicChartToEuclidean hK u =ᵐ[volume]
      (UpperHalfPlane.coe '' K).indicator (fun w ↦ u (UpperHalfPlane.ofComplex w)) := by
  let h := (hyperbolic_compact_image_measure_comparison hK).choose_spec.choose_spec.1
  let v := Lp.compMeasurePreserving UpperHalfPlane.ofComplex
    (upperHalfPlane_ofComplex_measurePreserving (volume.restrict K)) u
  have he := (Measure.absolutelyContinuous_of_le_smul h).ae_eq
    (Lp.coeFn_compMeasurePreserving u (upperHalfPlane_ofComplex_measurePreserving (volume.restrict K)))
  have hh : dominatedL2 h v =ᵐ[volume.restrict (UpperHalfPlane.coe '' K)]
      fun w ↦ u (UpperHalfPlane.ofComplex w) := (dominatedL2_ae h v).trans he
  exact (zeroExtendL2_ae (hK.image continuous_coe).measurableSet _).trans
    ((ae_eq_restrict_iff_indicator_ae_eq (hK.image continuous_coe).measurableSet).mp hh)

theorem hyperbolic_ae_on_euclideanChart {K : Set ℍ} (hK : IsCompact K)
    {P : ℍ → Prop} (hP : ∀ᵐ z ∂(volume.restrict K), P z) :
    ∀ᵐ w ∂((volume : Measure ℂ).restrict (UpperHalfPlane.coe '' K)), P (UpperHalfPlane.ofComplex w) := by
  have hh := (upperHalfPlane_ofComplex_measurePreserving (volume.restrict K)).quasiMeasurePreserving.ae hP
  exact (Measure.absolutelyContinuous_of_le_smul
    (hyperbolic_compact_image_measure_comparison hK).choose_spec.choose_spec.1).ae_le hh

theorem hyperbolicChartToEuclidean_of_ae {K : Set ℍ} (hK : IsCompact K)
    (u : Lp ℂ 2 ((volume : Measure ℍ).restrict K)) (f : ℍ → ℂ)
    (hu : u =ᵐ[volume.restrict K] f) :
    hyperbolicChartToEuclidean hK u =ᵐ[volume]
      (UpperHalfPlane.coe '' K).indicator (fun w ↦ f (UpperHalfPlane.ofComplex w)) :=
  (hyperbolicChartToEuclidean_ae hK u).trans
    ((ae_eq_restrict_iff_indicator_ae_eq (hK.image continuous_coe).measurableSet).mp
      (hyperbolic_ae_on_euclideanChart hK hu))

def euclideanToHyperbolicChart {K : Set ℍ} (hK : IsCompact K) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 ((volume : Measure ℍ).restrict K) :=
  (Lp.compMeasurePreservingₗᵢ ℂ UpperHalfPlane.coe
    (⟨measurable_coe, rfl⟩ : MeasurePreserving UpperHalfPlane.coe
      ((volume : Measure ℍ).restrict K) (((volume : Measure ℍ).restrict K).map UpperHalfPlane.coe))).toContinuousLinearMap.comp
    ((dominatedL2 (hyperbolic_compact_image_measure_comparison hK).choose_spec.choose_spec.2).comp
      (LpToLpRestrictCLM ℂ ℂ ℂ volume 2 (UpperHalfPlane.coe '' K)))

theorem euclideanToHyperbolicChart_ae {K : Set ℍ} (hK : IsCompact K)
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    euclideanToHyperbolicChart hK u =ᵐ[(volume : Measure ℍ).restrict K]
      fun z ↦ u (z : ℂ) := by
  let h := (hyperbolic_compact_image_measure_comparison hK).choose_spec.choose_spec.2
  let v := LpToLpRestrictCLM ℂ ℂ ℂ volume 2 (UpperHalfPlane.coe '' K) u
  have hp : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℍ).restrict K)
      (((volume : Measure ℍ).restrict K).map UpperHalfPlane.coe) := ⟨measurable_coe, rfl⟩
  have he := (Measure.absolutelyContinuous_of_le_smul h).ae_eq
    (LpToLpRestrictCLM_coeFn ℂ (UpperHalfPlane.coe '' K) u)
  exact (Lp.coeFn_compMeasurePreserving (dominatedL2 h v) hp).trans
    (hp.quasiMeasurePreserving.ae ((dominatedL2_ae h v).trans he))

theorem euclideanToHyperbolicChart_of_ae {K : Set ℍ} (hK : IsCompact K)
    (u : Lp ℂ 2 (volume : Measure ℂ)) (f : ℂ → ℂ) (hu : u =ᵐ[volume] f) :
    euclideanToHyperbolicChart hK u =ᵐ[(volume : Measure ℍ).restrict K]
      fun z ↦ f (z : ℂ) := by
  have h := (hyperbolic_compact_image_measure_comparison hK).choose_spec.choose_spec.2
  have hp : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℍ).restrict K)
      (((volume : Measure ℍ).restrict K).map UpperHalfPlane.coe) := ⟨measurable_coe, rfl⟩
  exact (euclideanToHyperbolicChart_ae hK u).trans (hp.quasiMeasurePreserving.ae
    ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (ae_restrict_of_ae hu)))

end SelbergZeta
