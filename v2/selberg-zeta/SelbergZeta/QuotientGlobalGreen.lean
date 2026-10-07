import SelbergZeta.HyperbolicCompactTestGreen
import SelbergZeta.QuotientCoreConjugate
import SelbergZeta.QuotientChartTestPairing

/-! Global-to-local Green identity on the constructed quotient completion,
using compact tests whose support may cross identified domain sides. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff SchwartzMap LineDeriv Laplacian InnerProductSpace

namespace SelbergZeta

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K)

/-- A genuine quotient energy test obtained by periodizing the conjugate
of a compact covering-space test. No restriction to the domain interior. -/
def quotientDistributionTest (φ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im}) : quotientSobolev (G := Γ) D :=
  quotientSmoothCoreInclusion (G := Γ) D (quotientSmoothCoreConj
    (quotientCompactPeriodizedTest Γ hDc φ (φ.smooth ⊤) hc
      (by simpa only [UpperHalfPlane.range_coe] using hs)))

/-- The distributional Laplacian pairing equals minus the global energy
pairing, on every compact covering chart and for all completed elements. -/
theorem quotientDistributionTest_green
    (φ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im})
    (hφK : tsupport φ ⊆ UpperHalfPlane.coe '' K)
    (u : quotientSobolev (G := Γ) D) :
    quotientDirichletForm D (quotientDistributionTest Γ hDc φ hc hs) u =
      -(quotientChartEuclideanValue Γ hD hDc hK u : 𝓢'(ℂ, ℂ)) (Δ φ) := by
  refine (quotientSmoothCoreInclusion_denseRange (G := Γ) D).induction_on u ?_ ?_
  · exact isClosed_eq (continuous_const.inner (quotientSobolevGradient (G := Γ) D).continuous)
      (((continuous_L2_distribution_eval (Δ φ)).comp
        (quotientChartEuclideanValue Γ hD hDc hK).continuous).neg)
  · intro q
    let r := quotientCompactPeriodizedTest Γ hDc φ (φ.smooth ⊤) hc
      (by simpa only [UpperHalfPlane.range_coe] using hs)
    change quotientDirichletForm D
      (quotientSmoothCoreInclusion (G := Γ) D (quotientSmoothCoreConj r)) _ = _
    rw [quotientSmoothCoreConj_dirichlet]
    change (∫ z in D, hyperbolicBilinearDensity Γ q.1
      (quotientLiftCoordinates (G := Γ) (smoothAutomorphicPeriodization (G := Γ) φ)) z) = _
    rw [integral_hyperbolicBilinearDensity_periodization Γ hD q.1 q.2.1
      (φ.smooth ⊤) hc (by simpa only [UpperHalfPlane.range_coe] using hs),
      hyperbolicBilinearDensity_green Γ q.1 q.2.1 φ hc hs,
      quotientChartEuclideanValue_core_eval Γ hD hDc hK q (Δ φ)
        ((schwartz_laplacian_tsupport_subset φ).trans hφK)]

end SelbergZeta
