import SelbergZeta.QuotientLocalizedRellich
import SelbergZeta.QuotientCompactCutoff
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Rellich compact embedding for the actual quotient Sobolev completion
when the action admits a relatively compact fundamental domain. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped SchwartzMap ContDiff ENNReal

namespace SelbergZeta

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D : Set ℍ} (hD : IsFundamentalDomain Γ D volume) (hDc : IsCompact (closure D))

def hyperbolicClosureRestrict (D : Set ℍ) :
    Lp ℂ 2 ((volume : Measure ℍ).restrict (closure D)) →L[ℂ]
      Lp ℂ 2 ((volume : Measure ℍ).restrict D) :=
  dominatedL2 (N := 1) (by
    simpa only [Nat.cast_one, one_smul] using
      Measure.restrict_mono_set (volume : Measure ℍ) (subset_closure (s := D)))

def euclideanToQuotientL2 : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
    Lp ℂ 2 (orbitMeasure (G := Γ) volume D) :=
  (automorphicPullback (G := Γ) volume D).toContinuousLinearMap.adjoint.comp
    ((hyperbolicClosureRestrict D).comp (euclideanToHyperbolicChart hDc))

theorem quotientLocalizedValue_recover {K : Set ℍ} (hK : IsCompact K)
    (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K)
    (hχD : ∀ z ∈ D, χ (z : ℂ) = 1) (u : quotientSobolev (G := Γ) D) :
    euclideanToQuotientL2 Γ hDc (quotientLocalizedValue Γ hD hDc hK χ u) =
      quotientSobolevInclusion (G := Γ) D u := by
  refine (quotientSmoothCoreInclusion_denseRange (G := Γ) D).induction_on u ?_ ?_
  · exact isClosed_eq ((euclideanToQuotientL2 Γ hDc).continuous.comp
      (quotientLocalizedValue Γ hD hDc hK χ).continuous) (quotientSobolevInclusion (G := Γ) D).continuous
  · intro q
    rw [quotientLocalizedValue_core Γ hD hDc hK χ hc hs hχK q]
    let Φ := upperHalfPlaneCutoff χ hc hs (quotientLiftCoordinates (G := Γ) q.1) q.2.1
    have hback : hyperbolicClosureRestrict D (euclideanToHyperbolicChart hDc (Φ.toLp 2 volume)) =
        automorphicPullback (G := Γ) volume D (q.2.2.1.toLp q.1) := by
      apply Lp.ext
      have he := (Measure.restrict_mono_set (volume : Measure ℍ) (subset_closure (s := D))).absolutelyContinuous.ae_eq
        (euclideanToHyperbolicChart_of_ae hDc (Φ.toLp 2 volume) Φ (Φ.coeFn_toLp 2 volume))
      have hp := (quotient_projection_measurePreserving (G := Γ) volume D).quasiMeasurePreserving.ae
        q.2.2.1.coeFn_toLp
      have hd := dominatedL2_ae (N := 1)
        (by simpa only [Nat.cast_one, one_smul] using
          Measure.restrict_mono_set (volume : Measure ℍ) (subset_closure (s := D)))
        (euclideanToHyperbolicChart hDc (Φ.toLp 2 volume))
      filter_upwards [hd, he, automorphicPullback_apply_ae volume D (q.2.2.1.toLp q.1), hp,
        ae_restrict_mem₀ hD.nullMeasurableSet] with z h₁ h₂ h₃ h₄ hz
      change _ = Φ (z : ℂ) at h₂
      calc
        _ = euclideanToHyperbolicChart hDc (Φ.toLp 2 volume) z := h₁
        _ = Φ (z : ℂ) := h₂
        _ = q.1 (Quotient.mk _ z) := by
          change χ (z : ℂ) * quotientLiftCoordinates (G := Γ) q.1 (z : ℂ) = q.1 (Quotient.mk _ z)
          simp only [hχD z hz, one_mul, quotientLiftCoordinates, UpperHalfPlane.ofComplex_apply]
        _ = _ := (h₃.trans h₄).symm
    change (automorphicPullback (G := Γ) volume D).toContinuousLinearMap.adjoint
      (hyperbolicClosureRestrict D (euclideanToHyperbolicChart hDc (Φ.toLp 2 volume))) = _
    rw [hback]
    exact congrArg (fun A : Lp ℂ 2 (orbitMeasure (G := Γ) volume D) →L[ℂ]
      Lp ℂ 2 (orbitMeasure (G := Γ) volume D) ↦ A (q.2.2.1.toLp q.1))
        (automorphicPullback (G := Γ) volume D).adjoint_comp_self

/-- Compact embedding derived for the constructed quotient energy completion;
no compactness assumption on the inclusion is used. -/
theorem quotientSobolevInclusion_compact (hD : IsFundamentalDomain Γ D volume)
    (hDc : IsCompact (closure D)) : IsCompactOperator (quotientSobolevInclusion (G := Γ) D) := by
  obtain ⟨χ, hc, hs, hχD⟩ := upperHalfPlane_compact_cutoff hDc
  obtain ⟨K, hK, hχK⟩ := upperHalfPlane_cutoff_chart χ hc hs
  have hj := quotientLocalizedValue_compact Γ hD hDc hK χ hc hs hχK
  have he : (euclideanToQuotientL2 Γ hDc).comp (quotientLocalizedValue Γ hD hDc hK χ) =
      quotientSobolevInclusion (G := Γ) D := by
    apply ContinuousLinearMap.ext
    exact quotientLocalizedValue_recover Γ hD hDc hK χ hc hs hχK hχD
  rw [← he]
  exact hj.clm_comp (euclideanToQuotientL2 Γ hDc)

end SelbergZeta
