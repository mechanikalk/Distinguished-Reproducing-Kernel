import SelbergZeta.QuotientChartSobolev
import SelbergZeta.QuotientSmoothCoreCoordinates
import SelbergZeta.HyperbolicChartL2
import SelbergZeta.UpperHalfPlaneCutoff
import SelbergZeta.RellichCutoff

/-! Euclidean localization of the completed quotient Sobolev space and
Rellich compactness for each compactly supported coordinate cutoff. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped SchwartzMap ContDiff LineDeriv

namespace SelbergZeta

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K)

def quotientChartEuclideanValue :
    quotientSobolev (G := Γ) D →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (hyperbolicChartToEuclidean hK).comp
    ((quotientEnergyValueOnDomain (G := Γ) K).comp
      ((quotientSobolev (G := Γ) K).subtypeL.comp (quotientSobolevChart Γ hD hDc hK)))

def quotientChartEuclideanGradient (i : Fin 2) :
    quotientSobolev (G := Γ) D →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (hyperbolicChartToEuclidean hK).comp
    ((quotientEnergyGradientComponent (G := Γ) K i).comp
      ((quotientSobolev (G := Γ) K).subtypeL.comp (quotientSobolevChart Γ hD hDc hK)))

def quotientLocalizedValue (χ : 𝓢(ℂ, ℂ)) :
    quotientSobolev (G := Γ) D →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (schwartzCutoffL2CLM χ).comp (quotientChartEuclideanValue Γ hD hDc hK)

def quotientLocalizedDerivative (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (i : Fin 2) :
    quotientSobolev (G := Γ) D →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (schwartzCutoffL2CLM (∂_{quotientFrameAxis i} χ)).comp
      (quotientChartEuclideanValue Γ hD hDc hK) +
    (schwartzCutoffL2CLM (inverseHeightCutoff χ hc hs)).comp
      (quotientChartEuclideanGradient Γ hD hDc hK i)

theorem quotientChartEuclideanValue_core_ae (q : quotientSmoothCore (G := Γ) D) :
    quotientChartEuclideanValue Γ hD hDc hK (quotientSmoothCoreInclusion (G := Γ) D q) =ᵐ[volume]
      (UpperHalfPlane.coe '' K).indicator (quotientLiftCoordinates (G := Γ) q.1) := by
  change hyperbolicChartToEuclidean hK
    (quotientEnergyValueOnDomain (G := Γ) K (quotientSobolevChart Γ hD hDc hK
      (quotientSmoothCoreInclusion (G := Γ) D q)).1) =ᵐ[volume] _
  rw [quotientSobolevChart_on_core]
  let r := quotientSmoothCoreRestrict Γ hD hDc hK q
  apply hyperbolicChartToEuclidean_of_ae hK _ (fun z ↦ q.1 (Quotient.mk _ z))
  have he := (quotient_projection_measurePreserving (G := Γ) volume K).quasiMeasurePreserving.ae
    r.2.2.1.coeFn_toLp
  exact (automorphicPullback_apply_ae volume K (r.2.2.1.toLp r.1)).trans he

theorem quotientChartEuclideanGradient_core_ae (q : quotientSmoothCore (G := Γ) D) (i : Fin 2) :
    quotientChartEuclideanGradient Γ hD hDc hK i (quotientSmoothCoreInclusion (G := Γ) D q) =ᵐ[volume]
      (UpperHalfPlane.coe '' K).indicator (fun w ↦ quotientFrameDerivative (G := Γ) q.1
        (quotientFrameAxis i) (UpperHalfPlane.ofComplex w)) := by
  change hyperbolicChartToEuclidean hK
    (quotientEnergyGradientComponent (G := Γ) K i (quotientSobolevChart Γ hD hDc hK
      (quotientSmoothCoreInclusion (G := Γ) D q)).1) =ᵐ[volume] _
  rw [quotientSobolevChart_on_core]
  let r := quotientSmoothCoreRestrict Γ hD hDc hK q
  apply hyperbolicChartToEuclidean_of_ae hK
  have hr : r.1 = q.1 := quotientSmoothCoreRestrict_value Γ hD hDc hK q
  simpa only [hr] using quotientSmoothCore_gradient_ae K r i

theorem quotientLocalizedValue_core (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K)
    (q : quotientSmoothCore (G := Γ) D) :
    quotientLocalizedValue Γ hD hDc hK χ (quotientSmoothCoreInclusion (G := Γ) D q) =
      (upperHalfPlaneCutoff χ hc hs (quotientLiftCoordinates (G := Γ) q.1) q.2.1).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [schwartzCutoffL2_ae χ
      (quotientChartEuclideanValue Γ hD hDc hK (quotientSmoothCoreInclusion (G := Γ) D q)),
    quotientChartEuclideanValue_core_ae Γ hD hDc hK q,
    (upperHalfPlaneCutoff χ hc hs (quotientLiftCoordinates (G := Γ) q.1) q.2.1).coeFn_toLp 2 volume]
    with w h₁ h₂ h₃
  rw [h₃, upperHalfPlaneCutoff_apply]
  change (schwartzCutoffL2 χ _) w = _
  calc
    _ = χ w * (quotientChartEuclideanValue Γ hD hDc hK (quotientSmoothCoreInclusion (G := Γ) D q)) w := h₁
    _ = χ w * (UpperHalfPlane.coe '' K).indicator (quotientLiftCoordinates (G := Γ) q.1) w := congrArg (χ w * ·) h₂
    _ = _ := by
      by_cases hw : w ∈ UpperHalfPlane.coe '' K
      · rw [indicator_of_mem hw]
      · simp only [indicator_of_notMem hw,
          image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hχK h)), zero_mul]

theorem quotientLocalizedDerivative_core (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K)
    (q : quotientSmoothCore (G := Γ) D) (i : Fin 2) :
    quotientLocalizedDerivative Γ hD hDc hK χ hc hs i (quotientSmoothCoreInclusion (G := Γ) D q) =
      (∂_{quotientFrameAxis i} (upperHalfPlaneCutoff χ hc hs (quotientLiftCoordinates (G := Γ) q.1) q.2.1) :
        𝓢(ℂ, ℂ)).toLp 2 volume := by
  let u := quotientSmoothCoreInclusion (G := Γ) D q
  let v := quotientChartEuclideanValue Γ hD hDc hK u
  let g := quotientChartEuclideanGradient Γ hD hDc hK i u
  let Φ := upperHalfPlaneCutoff χ hc hs (quotientLiftCoordinates (G := Γ) q.1) q.2.1
  let e := quotientFrameAxis i
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (schwartzCutoffL2 (∂_{e} χ) v)
      (schwartzCutoffL2 (inverseHeightCutoff χ hc hs) g),
    schwartzCutoffL2_ae (∂_{e} χ) v, schwartzCutoffL2_ae (inverseHeightCutoff χ hc hs) g,
    quotientChartEuclideanValue_core_ae Γ hD hDc hK q,
    quotientChartEuclideanGradient_core_ae Γ hD hDc hK q i,
    (∂_{e} Φ : 𝓢(ℂ, ℂ)).coeFn_toLp 2 volume] with w ha hv hg hval hgrad hΦ
  change (schwartzCutoffL2 (∂_{e} χ) v + schwartzCutoffL2 (inverseHeightCutoff χ hc hs) g) w = _
  rw [ha, Pi.add_apply, hv, hg, hΦ]
  change v w = _ at hval
  change g w = _ at hgrad
  rw [hval, hgrad, inverseHeightCutoff_apply]
  by_cases hw : w ∈ UpperHalfPlane.coe '' K
  · obtain ⟨z, _, rfl⟩ := hw
    rw [indicator_of_mem (mem_image_of_mem _ ‹z ∈ K›),
      indicator_of_mem (mem_image_of_mem _ ‹z ∈ K›), UpperHalfPlane.ofComplex_apply,
      upperHalfPlaneCutoff_derivative]
    unfold quotientFrameDerivative
    rw [Complex.real_smul]
    have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
    simp only [UpperHalfPlane.coe_im]
    dsimp only [e]
    field_simp
  · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero, mul_zero, zero_add]
    symm
    apply image_eq_zero_of_notMem_tsupport
    intro hd
    apply hw
    apply hχK
    have hsd : tsupport ((∂_{e} Φ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ⊆ tsupport (Φ : ℂ → ℂ) := by
      simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
        (tsupport_fderiv_apply_subset (f := (Φ : ℂ → ℂ)) ℝ e)
    exact tsupport_mul_subset_left (hsd hd)

theorem quotientLocalizedValue_weakDerivative (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K)
    (u : quotientSobolev (G := Γ) D) (i : Fin 2) :
    ∂_{quotientFrameAxis i} (quotientLocalizedValue Γ hD hDc hK χ u : 𝓢'(ℂ, ℂ)) =
      (quotientLocalizedDerivative Γ hD hDc hK χ hc hs i u : 𝓢'(ℂ, ℂ)) := by
  refine (quotientSmoothCoreInclusion_denseRange (G := Γ) D).induction_on u ?_ ?_
  · apply isClosed_eq
    · exact (LineDeriv.continuous_lineDerivOp _).comp
        ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp
          (quotientLocalizedValue Γ hD hDc hK χ).continuous)
    · exact (Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp
        (quotientLocalizedDerivative Γ hD hDc hK χ hc hs i).continuous
  · intro q
    rw [quotientLocalizedValue_core Γ hD hDc hK χ hc hs hχK q,
      quotientLocalizedDerivative_core Γ hD hDc hK χ hc hs hχK q i]
    rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
    exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq _ _

/-- Compactness of the actual localized quotient inclusion. Both bounded
chart maps and their weak derivative equations are constructed above. -/
theorem quotientLocalizedValue_compact (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K) :
    IsCompactOperator (quotientLocalizedValue Γ hD hDc hK χ) := by
  apply cutoff_weakH1_compact Complex.orthonormalBasisOneI
    (quotientChartEuclideanValue Γ hD hDc hK)
    (quotientLocalizedDerivative Γ hD hDc hK χ hc hs) χ hc
  intro u i
  have he : Complex.orthonormalBasisOneI i = quotientFrameAxis i := by
    fin_cases i <;> simp [Complex.coe_orthonormalBasisOneI, quotientFrameAxis]
  rw [he]
  exact quotientLocalizedValue_weakDerivative Γ hD hDc hK χ hc hs hχK u i

end SelbergZeta
