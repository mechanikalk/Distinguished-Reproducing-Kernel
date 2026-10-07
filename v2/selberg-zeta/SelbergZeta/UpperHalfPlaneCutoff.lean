import SelbergZeta.RellichWeakH1
import SelbergZeta.HyperbolicSobolevTest

/-! Smooth compact localization in the covering coordinate plane. Only
smoothness inside the upper half-plane is required of the localized function. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane
open scoped SchwartzMap ContDiff LineDeriv

namespace SelbergZeta

theorem smooth_mul_of_tsupport_subset {χ F : ℂ → ℂ} {Ω : Set ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hF : ContDiffOn ℝ ∞ F Ω) (hΩ : IsOpen Ω)
    (hs : tsupport χ ⊆ Ω) : ContDiff ℝ ∞ (fun w ↦ χ w * F w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hF.contDiffAt (hΩ.mem_nhds (hs hw)))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hw] with z hz
    simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]

def upperHalfPlaneCutoff (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (F : ℂ → ℂ)
    (hF : ContDiffOn ℝ ∞ F {w : ℂ | 0 < w.im}) : 𝓢(ℂ, ℂ) :=
  (hc.mul_right (f' := F)).toSchwartzMap
    (smooth_mul_of_tsupport_subset (χ.smooth ⊤) hF isOpen_upperHalfPlaneSet hs)

theorem upperHalfPlaneCutoff_apply (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (F : ℂ → ℂ)
    (hF : ContDiffOn ℝ ∞ F {w : ℂ | 0 < w.im}) (w : ℂ) :
    upperHalfPlaneCutoff χ hc hs F hF w = χ w * F w := rfl

theorem upperHalfPlaneCutoff_derivative (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (F : ℂ → ℂ)
    (hF : ContDiffOn ℝ ∞ F {w : ℂ | 0 < w.im}) (e : ℂ) (z : ℍ) :
    (∂_{e} (upperHalfPlaneCutoff χ hc hs F hF) : 𝓢(ℂ, ℂ)) (z : ℂ) =
      (∂_{e} χ : 𝓢(ℂ, ℂ)) z * F z + χ z * fderiv ℝ F z e := by
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ ((χ : ℂ → ℂ) * F) (z : ℂ) e = _
  rw [fderiv_mul χ.differentiableAt
    (hF.differentiableOn (by simp) _ z.im_pos |>.differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))]
  simp [ContinuousLinearMap.add_apply, smul_eq_mul, mul_comm, add_comm]

theorem inverse_height_smooth :
    ContDiffOn ℝ ∞ (fun w : ℂ ↦ (w.im : ℂ)⁻¹) {w : ℂ | 0 < w.im} := by
  apply (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).contDiffOn.inv
  intro w hw
  change (w.im : ℂ) ≠ 0
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hw)

def inverseHeightCutoff (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) : 𝓢(ℂ, ℂ) :=
  upperHalfPlaneCutoff χ hc hs (fun w : ℂ ↦ (w.im : ℂ)⁻¹) inverse_height_smooth

theorem inverseHeightCutoff_apply (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (w : ℂ) :
    inverseHeightCutoff χ hc hs w = χ w * (w.im : ℂ)⁻¹ := rfl

end SelbergZeta
