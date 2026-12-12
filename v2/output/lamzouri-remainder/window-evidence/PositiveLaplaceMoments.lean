import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace CompactDualSpectrum

/-- The kth nonnegative Taylor term used to move a Laplace transform
from the real parameter s to s-h, at a time t on the positive half-line. -/
def laplaceTaylorTerm (F : ℝ → ℝ) (s h : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (h * t) ^ k / (k.factorial : ℝ) * (F t * Real.exp (-s * t))

/-- Positivity converts a summable series of integrated Taylor moments into
actual integrability at the new parameter. The measure is arbitrary.
Integrability of each moment is explicit, so divergent totalized integrals
cannot supply spurious Taylor coefficients. -/
theorem laplace_integrable_left_of_summable_moments
    (μ : Measure ℝ) {F : ℝ → ℝ} (hF : Measurable F)
    (hFpos : ∀ᵐ t ∂μ.restrict (Ici 0), 0 ≤ F t)
    (s : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hm : ∀ k, IntegrableOn (laplaceTaylorTerm F s h k) (Ici 0) μ)
    (hsum : Summable (fun k ↦ ∫ t in Ici 0, laplaceTaylorTerm F s h k t ∂μ)) :
    IntegrableOn (fun t ↦ F t * Real.exp (-(s - h) * t)) (Ici 0) μ ∧
    HasSum (fun k ↦ ∫ t in Ici 0, laplaceTaylorTerm F s h k t ∂μ)
      (∫ t in Ici 0, F t * Real.exp (-(s - h) * t) ∂μ) := by
  let ν := μ.restrict (Ici 0)
  let P := laplaceTaylorTerm F s h
  let G := fun t ↦ F t * Real.exp (-(s - h) * t)
  have hterm : ∀ᵐ t ∂ν, ∀ k, 0 ≤ P k t := by
    filter_upwards [hFpos, ae_restrict_mem (μ := μ) (measurableSet_Ici (a := (0 : ℝ)))] with t hf ht
    intro k
    change 0 ≤ (h * t) ^ k / (k.factorial : ℝ) * (F t * Real.exp (-s * t))
    have ht0 : 0 ≤ t := ht
    positivity
  have hG : 0 ≤ᵐ[ν] G :=
    hFpos.mono fun t hf ↦ mul_nonneg hf (Real.exp_pos _).le
  have hseries (t : ℝ) : HasSum (fun k ↦ P k t) (G t) := by
    have e : HasSum (fun k : ℕ ↦ (h * t)^k / (k.factorial : ℝ)) (Real.exp (h * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have eqn : Real.exp (h * t) * (F t * Real.exp (-s * t)) = G t := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    exact eqn ▸ e.mul_right _
  have hkey : (∫⁻ t, ENNReal.ofReal (G t) ∂ν) =
      ∑' k, ENNReal.ofReal (∫ t, P k t ∂ν) := calc
    _ = ∫⁻ t, ∑' k, ENNReal.ofReal (P k t) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hterm] with t hp
      rw [← (hseries t).tsum_eq, ENNReal.ofReal_tsum_of_nonneg hp (hseries t).summable]
    _ = ∑' k, ∫⁻ t, ENNReal.ofReal (P k t) ∂ν := lintegral_tsum fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hm k).1.aemeasurable
    _ = _ := tsum_congr fun k ↦
      (ofReal_integral_eq_lintegral_ofReal (hm k) (hterm.mono fun _ hp ↦ hp k)).symm
  have hGm : Measurable G := hF.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hGi : Integrable G ν := ⟨hGm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hG).mpr (hkey ▸ hsum.tsum_ofReal_lt_top)⟩
  refine ⟨hGi, ?_⟩
  have hcoeff (k : ℕ) : 0 ≤ ∫ t, P k t ∂ν := integral_nonneg_of_ae (hterm.mono fun _ hp ↦ hp k)
  have hval := ofReal_integral_eq_lintegral_ofReal hGi hG
  rw [hkey, ← ENNReal.ofReal_tsum_of_nonneg hcoeff hsum] at hval
  have heq : (∫ t, G t ∂ν) = ∑' k, ∫ t, P k t ∂ν := by
    simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hG),
      ENNReal.toReal_ofReal (tsum_nonneg hcoeff)] using congrArg ENNReal.toReal hval
  exact heq.symm ▸ hsum.hasSum

end CompactDualSpectrum
#print axioms CompactDualSpectrum.laplace_integrable_left_of_summable_moments
