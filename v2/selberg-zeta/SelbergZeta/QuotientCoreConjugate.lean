import SelbergZeta.QuotientSmoothCoreCoordinates
import SelbergZeta.PeriodizedEnergyUnfolding

/-! Conjugation on the smooth quotient core and its bilinear energy pairing.
These identities connect the Hilbert variational equation to complex-linear
distributional testing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff InnerProductSpace

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ]

theorem quotientFrameDerivative_conj (q : Quotient (MulAction.orbitRel G ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates (G := G) q) {w : ℂ | 0 < w.im}) (e : ℂ) :
    quotientFrameDerivative (G := G) (star q) e = star (quotientFrameDerivative (G := G) q e) := by
  funext z
  have hd := (hq.differentiableOn (by simp) _ z.im_pos).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have he := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (z : ℂ) hd.hasFDerivAt
  have he' : fderiv ℝ (quotientLiftCoordinates (G := G) (star q)) (z : ℂ) =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (quotientLiftCoordinates (G := G) q) (z : ℂ)) := he.fderiv
  simp only [quotientFrameDerivative, he', ContinuousLinearMap.comp_apply, Pi.star_apply]
  simp [Complex.real_smul]

def quotientSmoothCoreConj {D : Set ℍ} (q : quotientSmoothCore (G := G) D) :
    quotientSmoothCore (G := G) D := by
  refine ⟨star q.1, ?_, q.2.2.1.star, ?_, ?_⟩
  · exact Complex.conjCLE.contDiff.comp_contDiffOn q.2.1
  · rw [quotientFrameDerivative_conj q.1 q.2.1 1]
    exact q.2.2.2.1.star
  · rw [quotientFrameDerivative_conj q.1 q.2.1 Complex.I]
    exact q.2.2.2.2.star

theorem quotientSmoothCoreConj_value {D : Set ℍ} (q : quotientSmoothCore (G := G) D) :
    (quotientSmoothCoreConj q).1 = star q.1 := rfl

/-- The sesquilinear energy becomes the bilinear differential density after
conjugating the test. -/
theorem quotientSmoothCoreConj_dirichlet
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) {D : Set ℍ}
    (q r : quotientSmoothCore (G := Γ) D) :
    quotientDirichletForm D
      (quotientSmoothCoreInclusion (G := Γ) D (quotientSmoothCoreConj r))
      (quotientSmoothCoreInclusion (G := Γ) D q) =
        ∫ z in D, hyperbolicBilinearDensity Γ q.1 (quotientLiftCoordinates (G := Γ) r.1) z := by
  let u := quotientSmoothCoreInclusion (G := Γ) D q
  let v := quotientSmoothCoreInclusion (G := Γ) D (quotientSmoothCoreConj r)
  change inner ℂ v.1.snd u.1.snd = _
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℂ) _ _) (L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  have hq0 := quotientSmoothCore_gradient_ae D q 0
  have hq1 := quotientSmoothCore_gradient_ae D q 1
  have hr0 := quotientSmoothCore_gradient_ae D (quotientSmoothCoreConj r) 0
  have hr1 := quotientSmoothCore_gradient_ae D (quotientSmoothCoreConj r) 1
  change u.1.snd.fst =ᵐ[volume.restrict D] _ at hq0
  change u.1.snd.snd =ᵐ[volume.restrict D] _ at hq1
  change v.1.snd.fst =ᵐ[volume.restrict D] _ at hr0
  change v.1.snd.snd =ᵐ[volume.restrict D] _ at hr1
  filter_upwards [hq0, hq1, hr0, hr1] with z hq0 hq1 hr0 hr1
  change inner ℂ (v.1.snd.fst z) (u.1.snd.fst z) +
    inner ℂ (v.1.snd.snd z) (u.1.snd.snd z) = _
  rw [hq0, hq1, hr0, hr1]
  simp only [quotientSmoothCoreConj_value,
    quotientFrameDerivative_conj r.1 r.2.1, Pi.star_apply, RCLike.inner_apply,
    starRingEnd_apply, star_star]
  simp only [quotientFrameAxis, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
    quotientFrameDerivative, hyperbolicBilinearDensity, complexDifferentialPairing, Complex.real_smul]
  ring

end SelbergZeta
