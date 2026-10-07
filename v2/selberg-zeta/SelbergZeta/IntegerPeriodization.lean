import SelbergZeta.ConvolutionPeriodization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! Unfolding an absolutely integrable function over the integer translates of
the unit interval. These lemmas justify the constant-term integral, including
the sum/integral interchange. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SelbergZeta

def integerPeriodization (f : ℝ → ℂ) (a x : ℝ) : ℂ := ∑' n : ℤ, f (x + n + a)

theorem hasSum_integer_translate_norm_integrals {f : ℝ → ℂ} (hf : Integrable f)
    (a : ℝ) :
    HasSum (fun n : ℤ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖f (x + n + a)‖)
      (∫ x : ℝ, ‖f x‖) := by
  have h := (hf.norm.comp_add_right a).hasSum_intervalIntegral_comp_add_int
  rw [integral_add_right_eq_self (fun x ↦ ‖f x‖) a] at h
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    integral_add_right_eq_self] using h

theorem integrableOn_integerPeriodization {f : ℝ → ℂ} (hf : Integrable f) (a : ℝ) :
    IntegrableOn (integerPeriodization f a) (Ioc 0 1) := by
  apply integrable_series_of_norm_integrals
  · intro n
    exact ((hf.comp_add_right a).comp_add_right (n : ℝ)).integrableOn
  · exact (hasSum_integer_translate_norm_integrals hf a).summable

theorem integral_integerPeriodization {f : ℝ → ℂ} (hf : Integrable f) (a : ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, integerPeriodization f a x) = ∫ x : ℝ, f x := by
  unfold integerPeriodization
  rw [← integral_tsum_of_summable_integral_norm
    (fun n : ℤ ↦ ((hf.comp_add_right a).comp_add_right (n : ℝ)).integrableOn)
    (hasSum_integer_translate_norm_integrals hf a).summable]
  have h := (hf.comp_add_right a).hasSum_intervalIntegral_comp_add_int
  rw [integral_add_right_eq_self f a] at h
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    integral_add_right_eq_self] using h.tsum_eq

theorem integral_norm_series_le {I X : Type*} [Countable I] [MeasurableSpace X]
    (μ : Measure X) (f : I → X → ℂ) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ) :
    (∫ x, ‖∑' i, f i x‖ ∂μ) ≤ ∑' i, ∫ x, ‖f i x‖ ∂μ := by
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun _ ↦
    integral_nonneg (fun _ ↦ norm_nonneg _)))).mp
  rw [ofReal_integral_norm_eq_lintegral_enorm
    (integrable_series_of_norm_integrals μ f hi hs),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hs]
  simp_rw [ofReal_integral_norm_eq_lintegral_enorm (hi _)]
  rw [← lintegral_tsum (fun i ↦ (hi i).1.enorm)]
  exact lintegral_mono (fun _ ↦ enorm_tsum_le_tsum_enorm)

theorem integral_norm_integerPeriodization_le {f : ℝ → ℂ} (hf : Integrable f) (a : ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, ‖integerPeriodization f a x‖) ≤ ∫ x : ℝ, ‖f x‖ := by
  exact (integral_norm_series_le (volume.restrict (Ioc 0 1))
    (fun (n : ℤ) x ↦ f (x + n + a))
    (fun n ↦ ((hf.comp_add_right a).comp_add_right (n : ℝ)).integrableOn)
    (hasSum_integer_translate_norm_integrals hf a).summable).trans_eq
      (hasSum_integer_translate_norm_integrals hf a).tsum_eq

end SelbergZeta
