import SelbergZeta.HyperbolicWeakDerivative

/-!
Closability of the actual quotient gradient. The weak identities are first
proved for smooth automorphic jets, then extended to their energy completion
as kernels of continuous linear functionals. Test-function separation proves
injectivity of the quotient value map on open finite-area domains.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set UpperHalfPlane
open scoped ContDiff InnerProductSpace

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ]

def quotientFrameAxis (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

def quotientEnergyGradientComponent (D : Set ℍ) (i : Fin 2) :
    quotientEnergyJet (G := G) D →L[ℂ] Lp ℂ 2 (volume.restrict D) :=
  if i = 0 then (WithLp.fstL 2 ℂ _ _).comp (WithLp.sndL 2 ℂ _ _)
  else (WithLp.sndL 2 ℂ _ _).comp (WithLp.sndL 2 ℂ _ _)

def quotientEnergyValueOnDomain (D : Set ℍ) :
    quotientEnergyJet (G := G) D →L[ℂ] Lp ℂ 2 (volume.restrict D) :=
  (automorphicPullback (G := G) volume D).toContinuousLinearMap.comp (WithLp.fstL 2 ℂ _ _)

def quotientWeakDerivativeConstraint {D : Set ℍ} (φ : hyperbolicSobolevTest D)
    (i : Fin 2) : quotientEnergyJet (G := G) D →L[ℂ] ℂ :=
  (innerSL ℂ (hyperbolicGradientTestL2 φ)).comp (quotientEnergyGradientComponent D i) +
    (innerSL ℂ (hyperbolicValueTestL2 φ (quotientFrameAxis i))).comp (quotientEnergyValueOnDomain D)

theorem hyperbolic_weak_L2_of_smooth {D : Set ℍ} (hD : MeasurableSet D)
    (φ : hyperbolicSobolevTest D) (e : ℂ) {F : ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F {w : ℂ | 0 < w.im})
    (v g : Lp ℂ 2 (volume.restrict D))
    (hv : v =ᵐ[volume.restrict D] fun z : ℍ ↦ F (z : ℂ))
    (hg : g =ᵐ[volume.restrict D] fun z : ℍ ↦ z.im • fderiv ℝ F (z : ℂ) e) :
    inner ℂ (hyperbolicGradientTestL2 φ) g + inner ℂ (hyperbolicValueTestL2 φ e) v = 0 := by
  rw [hyperbolicGradientTestL2_inner, hyperbolicValueTestL2_inner]
  have hleft : (∫ z in D, (z.im * φ.1 (z : ℂ)) • g z) =
      ∫ z in D, (z.im * φ.1 (z : ℂ)) • (z.im • fderiv ℝ F (z : ℂ) e) := by
    apply integral_congr_ae
    filter_upwards [hg] with z hz using congrArg ((z.im * φ.1 (z : ℂ)) • ·) hz
  have hright : (∫ z in D, (z.im ^ 2 * fderiv ℝ φ.1 (z : ℂ) e) • v z) =
      ∫ z in D, (z.im ^ 2 * fderiv ℝ φ.1 (z : ℂ) e) • F (z : ℂ) := by
    apply integral_congr_ae
    filter_upwards [hv] with z hz using congrArg ((z.im ^ 2 * fderiv ℝ φ.1 (z : ℂ) e) • ·) hz
  rw [hleft, hright, hyperbolic_frame_integration_by_parts hD φ hF e, neg_add_cancel]

theorem quotientSmoothJet_weakDerivative {D : Set ℍ} (hD : MeasurableSet D)
    (q : Quotient (MulAction.orbitRel G ℍ) → ℂ)
    (hq : MemLp q 2 (orbitMeasure volume D))
    (hx : MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D))
    (hy : MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D))
    (hs : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {z : ℂ | 0 < z.im})
    (φ : hyperbolicSobolevTest D) (i : Fin 2) :
    quotientWeakDerivativeConstraint φ i (quotientSmoothJet D q hq hx hy) = 0 := by
  have hv : automorphicPullback volume D (hq.toLp q) =ᵐ[volume.restrict D]
      fun z : ℍ ↦ quotientLiftCoordinates q (z : ℂ) := by
    have he := (quotient_projection_measurePreserving (G := G) volume D).quasiMeasurePreserving.ae
      hq.coeFn_toLp
    filter_upwards [automorphicPullback_apply_ae volume D (hq.toLp q), he] with z hz hqz
    simpa [quotientLiftCoordinates] using hz.trans hqz
  fin_cases i
  · change inner ℂ (hyperbolicGradientTestL2 φ) (hx.toLp _) +
      inner ℂ (hyperbolicValueTestL2 φ 1) (automorphicPullback volume D (hq.toLp q)) = 0
    exact hyperbolic_weak_L2_of_smooth hD φ 1 hs _ _ hv hx.coeFn_toLp
  · change inner ℂ (hyperbolicGradientTestL2 φ) (hy.toLp _) +
      inner ℂ (hyperbolicValueTestL2 φ Complex.I) (automorphicPullback volume D (hq.toLp q)) = 0
    exact hyperbolic_weak_L2_of_smooth hD φ Complex.I hs _ _ hv hy.coeFn_toLp

/-- Actual distributional equations hold on the completed quotient space. -/
theorem quotientSobolev_weakDerivative {D : Set ℍ} (hD : MeasurableSet D)
    (u : quotientSobolev (G := G) D) (φ : hyperbolicSobolevTest D) (i : Fin 2) :
    quotientWeakDerivativeConstraint φ i u.1 = 0 := by
  have hspan : Submodule.span ℂ (quotientSmoothJets (G := G) D) ≤
      (quotientWeakDerivativeConstraint (G := G) φ i).ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨q, hq, hx, hy, hs, rfl⟩
    exact quotientSmoothJet_weakDerivative hD q hq hx hy hs φ i
  exact (Submodule.topologicalClosure_minimal _ hspan
    (quotientWeakDerivativeConstraint (G := G) φ i).isClosed_ker) u.2

/-- The completed quotient energy space has no nonzero element with zero
L² value. Only openness and finite area of the domain are needed. -/
theorem quotientSobolevInclusion_injective {D : Set ℍ} (hD : IsOpen D)
    [IsFiniteMeasure (volume.restrict D)] :
    Function.Injective (quotientSobolevInclusion (G := G) D) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have hv : u.1.fst = 0 := hu
  have hd (i : Fin 2) : quotientEnergyGradientComponent D i u.1 = 0 := by
    apply hyperbolicGradientTestL2_separates hD
    intro φ
    have h := quotientSobolev_weakDerivative hD.measurableSet u φ i
    simpa [quotientWeakDerivativeConstraint, quotientEnergyValueOnDomain, hv] using h
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact hv
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simpa [quotientEnergyGradientComponent] using hd 0
    · simpa [quotientEnergyGradientComponent] using hd 1

end SelbergZeta
