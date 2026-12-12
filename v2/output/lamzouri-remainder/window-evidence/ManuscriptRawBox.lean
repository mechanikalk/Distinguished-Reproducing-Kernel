import TiltedPacketHeight

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology ENNReal
namespace CompactDualHeight

/-- The manuscript's normalized exponentially tilted box. -/
def rawBox (h t : ℝ) : ℝ :=
  (Icc (-h) h).indicator (fun u : ℝ ↦ Real.exp u / (2*Real.sinh h)) t

theorem rawBox_measurable (h : ℝ) : Measurable (rawBox h) :=
  (Real.measurable_exp.div_const _).indicator measurableSet_Icc

theorem rawBox_nonneg {h : ℝ} (hh : 0 ≤ h) (t : ℝ) : 0 ≤ rawBox h t := by
  apply indicator_nonneg fun u _ ↦ ?_
  exact div_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr hh))

theorem rawBox_integrable (h : ℝ) : Integrable (rawBox h) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  exact ((Real.continuous_exp.div_const _).continuousOn.integrableOn_compact isCompact_Icc)

theorem rawBox_integral {h : ℝ} (hh : 0 < h) : ∫ t, rawBox h t = 1 := by
  unfold rawBox
  rw [integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -h ≤ h),
    intervalIntegral.integral_div (2*Real.sinh h) Real.exp, integral_exp, Real.sinh_eq]
  have hp : Real.exp (-h) < Real.exp h := Real.exp_lt_exp.mpr (by linarith)
  field_simp [sub_ne_zero.mpr hp.ne']

theorem rawBox_laplace {h : ℝ} (hh : 0 < h) (z : ℂ) (hz : 1+z ≠ 0) :
    (∫ t : ℝ, Complex.exp (z*(t : ℂ)) * (rawBox h t : ℂ)) = tilted h (1+z) := by
  have heq : (fun t : ℝ ↦ Complex.exp (z*(t : ℂ)) * (rawBox h t : ℂ)) =
      (Icc (-h) h).indicator (fun t : ℝ ↦ Complex.exp ((1+z)*t)/(2*(Real.sinh h : ℂ))) := by
    ext t
    by_cases ht : t ∈ Icc (-h) h
    · simp only [rawBox, indicator_of_mem ht, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_exp, add_mul, one_mul, Complex.exp_add]
      ring
    · simp [rawBox, ht]
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  calc
    _ = (∫ t : ℝ in -h..h, Complex.exp ((1+z)*t)) / (2*(Real.sinh h : ℂ)) :=
      intervalIntegral.integral_div _ _
    _ = _ := by
      rw [integral_exp_mul_complex hz]
      simp only [tilted, Complex.sinh, Complex.ofReal_neg, mul_neg]
      rw [mul_comm (h : ℂ) (1+z)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end CompactDualHeight
#print axioms CompactDualHeight.rawBox_integral
#print axioms CompactDualHeight.rawBox_laplace
