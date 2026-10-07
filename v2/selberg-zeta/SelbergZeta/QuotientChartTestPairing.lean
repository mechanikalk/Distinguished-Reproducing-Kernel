import SelbergZeta.QuotientLocalizedRellich

/-! Continuous distributional testing of actual quotient chart values. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff SchwartzMap LineDeriv Laplacian

namespace SelbergZeta

theorem schwartz_lineDeriv_tsupport_subset (φ : 𝓢(ℂ, ℂ)) (e : ℂ) :
    tsupport (⇑(∂_{e} φ : 𝓢(ℂ, ℂ))) ⊆ tsupport (φ : ℂ → ℂ) :=
  tsupport_fderiv_apply_subset ℝ e

theorem schwartz_laplacian_tsupport_subset (φ : 𝓢(ℂ, ℂ)) :
    tsupport (⇑(Δ φ : 𝓢(ℂ, ℂ))) ⊆ tsupport (φ : ℂ → ℂ) := by
  rw [SchwartzMap.laplacian_eq_sum Complex.orthonormalBasisOneI]
  simp only [Fin.sum_univ_two]
  apply closure_minimal ?_ (isClosed_tsupport (φ : ℂ → ℂ))
  intro w hw
  by_contra hn
  have hz (e : ℂ) : (∂_{e} (∂_{e} φ) : 𝓢(ℂ, ℂ)) w = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hn
      (((schwartz_lineDeriv_tsupport_subset _ _).trans
        (schwartz_lineDeriv_tsupport_subset _ _)) h))
  apply hw
  change (∂_{Complex.orthonormalBasisOneI 0} (∂_{Complex.orthonormalBasisOneI 0} φ) : 𝓢(ℂ, ℂ)) w +
    (∂_{Complex.orthonormalBasisOneI 1} (∂_{Complex.orthonormalBasisOneI 1} φ) : 𝓢(ℂ, ℂ)) w = 0
  rw [hz, hz, add_zero]


variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K)

def quotientL2EuclideanChart : Lp ℂ 2 (orbitMeasure (G := Γ) volume D) →L[ℂ]
    Lp ℂ 2 (volume : Measure ℂ) :=
  (hyperbolicChartToEuclidean hK).comp (quotientCompactLift hD hDc hK)

theorem quotientL2EuclideanChart_on_sobolev (u : quotientSobolev (G := Γ) D) :
    quotientL2EuclideanChart Γ hD hDc hK (quotientSobolevInclusion (G := Γ) D u) =
      quotientChartEuclideanValue Γ hD hDc hK u := by
  change hyperbolicChartToEuclidean hK (quotientCompactLift hD hDc hK _) = _
  rw [← quotientSobolevChart_value Γ hD hDc hK]
  rfl

theorem quotientChartEuclideanValue_core_eval (q : quotientSmoothCore (G := Γ) D)
    (φ : 𝓢(ℂ, ℂ)) (hs : tsupport φ ⊆ UpperHalfPlane.coe '' K) :
    (quotientChartEuclideanValue Γ hD hDc hK
      (quotientSmoothCoreInclusion (G := Γ) D q) : 𝓢'(ℂ, ℂ)) φ =
        ∫ w : ℂ, φ w * quotientLiftCoordinates (G := Γ) q.1 w := by
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [quotientChartEuclideanValue_core_ae Γ hD hDc hK q] with w hw
  rw [hw, smul_eq_mul]
  by_cases hk : w ∈ UpperHalfPlane.coe '' K
  · rw [indicator_of_mem hk]
  · rw [indicator_of_notMem hk, image_eq_zero_of_notMem_tsupport (fun h ↦ hk (hs h)), zero_mul, zero_mul]

omit [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ] in
theorem continuous_L2_distribution_eval (φ : 𝓢(ℂ, ℂ)) :
    Continuous (fun u : Lp ℂ 2 (volume : Measure ℂ) ↦ (u : 𝓢'(ℂ, ℂ)) φ) :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).continuous.comp
    (Lp.toTemperedDistributionCLM ℂ volume 2).continuous

end SelbergZeta
