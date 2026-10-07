import SelbergZeta.WeakSobolevFourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Construct a smooth representative by the classical inverse Fourier
integral, and prove it agrees almost everywhere with the original L² value. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set FourierTransform
open scoped SchwartzMap ContDiff

namespace SelbergZeta

def inverseFourierRepresentative (u : Lp ℂ 2 (volume : Measure ℂ)) : ℂ → ℂ :=
  𝓕⁻ ((𝓕 u : Lp ℂ 2 volume) : ℂ → ℂ)

theorem inverseFourierRepresentative_smooth (u : Lp ℂ 2 (volume : Measure ℂ))
    (hu : ∀ n : ℕ, WeakSobolev n (u : 𝓢'(ℂ, ℂ))) :
    ContDiff ℝ ∞ (inverseFourierRepresentative u) := by
  have hf : ContDiff ℝ ∞ (𝓕 ((𝓕 u : Lp ℂ 2 volume) : ℂ → ℂ)) :=
    Real.contDiff_fourier (N := ⊤) (fun n _ ↦ weakSobolev_all_fourier_moments u hu n)
  have he : inverseFourierRepresentative u =
      fun x : ℂ ↦ 𝓕 ((𝓕 u : Lp ℂ 2 volume) : ℂ → ℂ) (-x) := by
    funext x
    exact Real.fourierInv_eq_fourier_neg _ x
  rw [he]
  exact hf.comp contDiff_neg

/-- The classical inverse Fourier integral has the distribution of the
original L² function, once its Fourier transform is integrable. -/
theorem inverseFourierRepresentative_pairing (u : Lp ℂ 2 (volume : Measure ℂ))
    (hu : Integrable ((𝓕 u : Lp ℂ 2 volume) : ℂ → ℂ)) (φ : 𝓢(ℂ, ℂ)) :
    (∫ x : ℂ, φ x * inverseFourierRepresentative u x) = (u : 𝓢'(ℂ, ℂ)) φ := by
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ ℂ) (μ := volume) (ν := volume) Real.continuous_fourierChar
    (by change Continuous (fun p : ℂ × ℂ ↦ -inner ℝ p.1 p.2); fun_prop) hu φ.integrable
  have hflip : (-innerₗ ℂ).flip = -innerₗ ℂ := by
    ext x y
    simp [real_inner_comm]
  rw [hflip] at hs
  change (∫ x : ℂ, 𝓕⁻ ((𝓕 u : Lp ℂ 2 volume) : ℂ → ℂ) x * φ x) =
    ∫ x : ℂ, (𝓕 u : Lp ℂ 2 volume) x * 𝓕⁻ (φ : ℂ → ℂ) x at hs
  have he : (∫ x : ℂ, φ x * inverseFourierRepresentative u x) =
      ∫ x : ℂ, (𝓕⁻ φ : 𝓢(ℂ, ℂ)) x * (𝓕 u : Lp ℂ 2 volume) x := by
    simpa only [smul_eq_mul, inverseFourierRepresentative, SchwartzMap.fourierInv_coe,
      mul_comm] using hs
  rw [he]
  have hp := congrArg (fun T : 𝓢'(ℂ, ℂ) ↦ T φ)
    (Lp.fourierInv_toTemperedDistribution_eq (𝓕 u : Lp ℂ 2 volume))
  rw [fourierInv_fourier_eq] at hp
  simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] using hp

/-- All finite weak Sobolev orders give an actual globally smooth function
in the same L² equivalence class. -/
theorem weakSobolev_all_smooth_representative (u : Lp ℂ 2 (volume : Measure ℂ))
    (hu : ∀ n : ℕ, WeakSobolev n (u : 𝓢'(ℂ, ℂ))) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ u =ᵐ[volume] F := by
  let F := inverseFourierRepresentative u
  have hF : ContDiff ℝ ∞ F := inverseFourierRepresentative_smooth u hu
  have hw : Integrable ((𝓕 u : Lp ℂ 2 volume) : ℂ → ℂ) := by
    apply integrable_norm_iff (Lp.aestronglyMeasurable (𝓕 u : Lp ℂ 2 volume)) |>.mp
    simpa only [pow_zero, one_mul] using weakSobolev_all_fourier_moments u hu 0
  refine ⟨F, hF, ?_⟩
  apply Filter.EventuallyEq.symm
  apply ae_eq_of_integral_contDiff_smul_eq hF.continuous.locallyIntegrable
    ((Lp.memLp u).locallyIntegrable (by norm_num))
  intro φ hφ hc
  have hs : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
  have hp := inverseFourierRepresentative_pairing u hw (hs.toSchwartzMap hd)
  simpa [Lp.toTemperedDistribution_apply, Complex.real_smul] using hp

end SelbergZeta
