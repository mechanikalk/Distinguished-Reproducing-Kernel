import SelbergZeta.QuotientGlobalGreen
import SelbergZeta.QuotientSobolevDense

/-! Unfold the right-hand side of the global variational equation against
arbitrary compact covering tests, with the hyperbolic density made explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff SchwartzMap InnerProductSpace

namespace SelbergZeta

def inverseSquaredHeightCutoff (φ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im}) : 𝓢(ℂ, ℂ) :=
  upperHalfPlaneCutoff φ hc hs (fun w ↦ ((w.im : ℂ)⁻¹) ^ 2) (inverse_height_smooth.pow 2)

theorem inverseSquaredHeightCutoff_apply (φ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im}) (w : ℂ) :
    inverseSquaredHeightCutoff φ hc hs w = φ w * (w.im : ℂ)⁻¹ ^ 2 := rfl

theorem inverseSquaredHeightCutoff_tsupport (φ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im}) :
    tsupport (⇑(inverseSquaredHeightCutoff φ hc hs)) ⊆ tsupport (φ : ℂ → ℂ) :=
  tsupport_mul_subset_left

theorem hyperbolic_test_integral_coe (φ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im}) (F : ℂ → ℂ) :
    (∫ z : ℍ, φ (z : ℂ) * F (z : ℂ)) =
      ∫ w : ℂ, inverseSquaredHeightCutoff φ hc hs w * F w := by
  have h := hyperbolic_setIntegral_coe (fun w : ℂ ↦ φ w * F w) MeasurableSet.univ
  rw [setIntegral_univ, image_univ, UpperHalfPlane.range_coe] at h
  change (∫ z : ℍ, φ (z : ℂ) * F (z : ℂ)) =
    ∫ w in upperHalfPlaneSet, (w.im ^ 2)⁻¹ • (φ w * F w) at h
  rw [h, setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw ↦ by
    have hz : φ w = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hs h))
    rw [hz, zero_mul, smul_zero])]
  apply integral_congr_ae
  filter_upwards [] with w
  simp only [inverseSquaredHeightCutoff_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
  ring

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K)

include hD in
theorem quotientDistributionTest_inner_core
    (φ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im}) (q : quotientSmoothCore (G := Γ) D) :
    inner ℂ (quotientSobolevInclusion (G := Γ) D (quotientDistributionTest Γ hDc φ hc hs))
      (quotientSobolevInclusion (G := Γ) D (quotientSmoothCoreInclusion (G := Γ) D q)) =
        ∫ z : ℍ, φ (z : ℂ) * quotientLiftCoordinates (G := Γ) q.1 (z : ℂ) := by
  let r := quotientCompactPeriodizedTest Γ hDc φ (φ.smooth ⊤) hc
    (by simpa only [UpperHalfPlane.range_coe] using hs)
  let v := quotientSmoothCoreInclusion (G := Γ) D (quotientSmoothCoreConj r)
  let u := quotientSmoothCoreInclusion (G := Γ) D q
  rw [← automorphicPullback_inner volume D, L2.inner_def]
  have he : (∫ z in D, inner ℂ
      (automorphicPullback (G := Γ) volume D (quotientSobolevInclusion (G := Γ) D v) z)
      (automorphicPullback (G := Γ) volume D (quotientSobolevInclusion (G := Γ) D u) z)) =
        ∫ z in D, r.1 (Quotient.mk _ z) * q.1 (Quotient.mk _ z) := by
    apply integral_congr_ae
    have hv := quotientSmoothCore_value_ae D (quotientSmoothCoreConj r)
    have hu := quotientSmoothCore_value_ae D q
    filter_upwards [hv, hu] with z hz hu
    change _ = (star r.1) (Quotient.mk _ z) at hz
    change _ = q.1 (Quotient.mk _ z) at hu
    change inner ℂ (quotientEnergyValueOnDomain (G := Γ) D v.1 z)
      (quotientEnergyValueOnDomain (G := Γ) D u.1 z) = _
    rw [hz, hu]
    simp [RCLike.inner_apply, mul_comm]
  change (∫ z in D, inner ℂ
      (automorphicPullback (G := Γ) volume D (quotientSobolevInclusion (G := Γ) D v) z)
      (automorphicPullback (G := Γ) volume D (quotientSobolevInclusion (G := Γ) D u) z)) = _
  rw [he]
  have hct : Continuous (fun z : ℍ ↦ q.1 (Quotient.mk _ z)) := by
    simpa only [quotientLiftCoordinates, UpperHalfPlane.ofComplex_apply, Function.comp_def] using
      q.2.1.continuousOn.comp_continuous continuous_coe (fun z ↦ z.im_pos)
  have hKφ : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport (φ : ℂ → ℂ)) :=
    (isEmbedding_coe.isInducing.isCompact_preimage_iff
      (by simpa only [UpperHalfPlane.range_coe] using hs)).mpr hc
  have hi : Integrable (fun z : ℍ ↦ φ (z : ℂ) * q.1 (Quotient.mk _ z)) :=
    ((φ.continuous.comp continuous_coe).mul hct).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact hKφ
        (fun z hz ↦ subset_tsupport (φ : ℂ → ℂ) hz)).mul_right)
  have hh := integral_periodization volume hD hi
  simpa only [r, quotientCompactPeriodizedTest, smoothAutomorphicPeriodization_mk,
    quotient_lift_invariant, tsum_mul_right, quotientLiftCoordinates,
    UpperHalfPlane.ofComplex_apply] using hh

include hD hDc hK in
/-- The quotient source pairs with a test as its lifted coordinate source
weighted by `y⁻²`. Density extends the identity to every quotient L² source. -/
theorem quotientDistributionTest_inner
    (hDo : IsOpen D)
    (hdisj : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    [IsFiniteMeasure (volume.restrict D)]
    (φ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im})
    (hφK : tsupport φ ⊆ UpperHalfPlane.coe '' K)
    (f : Lp ℂ 2 (orbitMeasure (G := Γ) volume D)) :
    inner ℂ (quotientSobolevInclusion (G := Γ) D (quotientDistributionTest Γ hDc φ hc hs)) f =
      (quotientL2EuclideanChart Γ hD hDc hK f : 𝓢'(ℂ, ℂ)) (inverseSquaredHeightCutoff φ hc hs) := by
  have hd := (hyperbolicQuotientSobolevInclusion_denseRange Γ hDo hdisj).comp
    (quotientSmoothCoreInclusion_denseRange (G := Γ) D)
    (quotientSobolevInclusion (G := Γ) D).continuous
  refine hd.induction_on f ?_ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id)
      ((continuous_L2_distribution_eval (inverseSquaredHeightCutoff φ hc hs)).comp
        (quotientL2EuclideanChart Γ hD hDc hK).continuous)
  · intro q
    dsimp only [Function.comp_def]
    change inner ℂ _ (quotientSobolevInclusion (G := Γ) D (quotientSmoothCoreInclusion (G := Γ) D q)) = _
    rw [quotientDistributionTest_inner_core Γ hD hDc φ hc hs q,
      quotientL2EuclideanChart_on_sobolev,
      quotientChartEuclideanValue_core_eval Γ hD hDc hK q (inverseSquaredHeightCutoff φ hc hs)
        ((inverseSquaredHeightCutoff_tsupport φ hc hs).trans hφK)]
    exact hyperbolic_test_integral_coe φ hc hs _

end SelbergZeta
