import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
Fourier analysis of distributional weak Laplace equations. Polynomial
multiplication is related to actual almost-everywhere products, including
unbounded multipliers. This lets an L² weak equation control the quadratic
Fourier weight without assuming differentiability of the solution.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set FourierTransform
open scoped SchwartzMap ContDiff LineDeriv Laplacian

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem temperedMultiplier_toLp {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (u : Lp ℂ 2 (volume : Measure E)) (hm : MemLp (fun x ↦ g x * u x) 2 volume) :
    (hm.toLp _ : 𝓢'(E, ℂ)) = TemperedDistribution.smulLeftCLM ℂ g (u : 𝓢'(E, ℂ)) := by
  ext φ
  simp only [Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  simp only [hx, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
  ring

theorem temperedMultiplier_eq_ae {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (u v : Lp ℂ 2 (volume : Measure E))
    (h : TemperedDistribution.smulLeftCLM ℂ g (u : 𝓢'(E, ℂ)) = (v : 𝓢'(E, ℂ))) :
    (fun x ↦ g x * u x) =ᵐ[volume] v := by
  have hloc : LocallyIntegrable (fun x ↦ g x * u x) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    simpa only [smul_eq_mul] using
      ((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact hK |>.continuousOn_smul
        hg.1.continuous.continuousOn hK
  apply ae_eq_of_integral_contDiff_smul_eq hloc ((Lp.memLp v).locallyIntegrable (by norm_num))
  intro φ hφ hc
  have hs : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
  have he := congrArg (fun T : 𝓢'(E, ℂ) ↦ T (hs.toSchwartzMap hd)) h
  simpa [Lp.toTemperedDistribution_apply, hg, Complex.real_smul, mul_assoc, mul_comm, mul_left_comm]
    using he

theorem temperedMultiplier_memLp {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (u v : Lp ℂ 2 (volume : Measure E))
    (h : TemperedDistribution.smulLeftCLM ℂ g (u : 𝓢'(E, ℂ)) = (v : 𝓢'(E, ℂ))) :
    MemLp (fun x ↦ g x * u x) 2 volume :=
  (Lp.memLp v).ae_eq (temperedMultiplier_eq_ae hg u v h).symm

/-- The Laplace symbol and the L² Fourier transform agree for arbitrary
distributional solutions, without smoothness assumptions. -/
theorem weakLaplacian_fourier_eq (u f : Lp ℂ 2 (volume : Measure E))
    (h : Δ (u : 𝓢'(E, ℂ)) = (f : 𝓢'(E, ℂ))) :
    ((𝓕 f : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) = -(2 * (Real.pi : ℂ)) ^ 2 •
      TemperedDistribution.smulLeftCLM ℂ (fun x : E ↦ (‖x‖ ^ 2 : ℝ))
        ((𝓕 u : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
  rw [← Lp.fourier_toTemperedDistribution_eq, ← h,
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_neg, RCLike.ofReal_pow,
    RCLike.ofReal_mul, RCLike.ofReal_ofNat, fourier_smul, fourier_fourierInv_eq,
    Lp.fourier_toTemperedDistribution_eq]
  rfl

theorem weakLaplacian_fourier_weight_memLp (u f : Lp ℂ 2 (volume : Measure E))
    (h : Δ (u : 𝓢'(E, ℂ)) = (f : 𝓢'(E, ℂ))) :
    MemLp (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) * (𝓕 u : Lp ℂ 2 volume) x) 2 volume := by
  let c : ℂ := -(2 * (Real.pi : ℂ)) ^ 2
  have hc : c ≠ 0 := by
    dsimp [c]
    exact neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)))
  have hm : (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  apply temperedMultiplier_memLp hm (𝓕 u) (c⁻¹ • 𝓕 f)
  have he := congrArg (c⁻¹ • ·) (weakLaplacian_fourier_eq u f h)
  change c⁻¹ • Lp.toTemperedDistribution (𝓕 f : Lp ℂ 2 volume) =
    c⁻¹ • c • TemperedDistribution.smulLeftCLM ℂ (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ))
      (Lp.toTemperedDistribution (𝓕 u : Lp ℂ 2 volume)) at he
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at he
  rw [← he]
  change c⁻¹ • (Lp.toTemperedDistributionCLM ℂ volume 2) (𝓕 f) =
    (Lp.toTemperedDistributionCLM ℂ volume 2) (c⁻¹ • 𝓕 f)
  exact (map_smul _ _ _).symm

end SelbergZeta
