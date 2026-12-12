import ManuscriptRawBox

noncomputable section
open MeasureTheory Set
namespace CompactDualHeight

/-- Autocorrelation of one tilted box, appearing as the first pair of factors
in the manuscript's infinite product. -/
def pairedHead (h u : ℝ) : ℝ := ∫ t : ℝ, rawBox h t * rawBox h (t-u)

private theorem overlap_formula (h u : ℝ) :
    pairedHead h u = ∫ t in Icc (max (-h) (u-h)) (min h (u+h)),
      Real.exp (2*t-u) / (4*(Real.sinh h)^2) := by
  unfold pairedHead
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  have hi : t ∈ Icc (max (-h) (u-h)) (min h (u+h)) ↔
      t ∈ Icc (-h) h ∧ t-u ∈ Icc (-h) h := by
    simp only [mem_Icc, max_le_iff, le_min_iff]
    constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases ht : t ∈ Icc (-h) h <;> by_cases hv : t-u ∈ Icc (-h) h
  · simp only [rawBox, indicator_of_mem ht, indicator_of_mem hv, indicator_of_mem (hi.mpr ⟨ht,hv⟩)]
    rw [show 2*t-u = t+(t-u) by ring, Real.exp_add]
    ring
  · simp [rawBox, ht, hv, hi]
  · simp [rawBox, ht, hv, hi]
  · simp [rawBox, ht, hv, hi]

private theorem integral_exp_overlap {a b : ℝ} (hab : a ≤ b) (h u : ℝ) :
    (∫ t in Icc a b, Real.exp (2*t-u)/(4*(Real.sinh h)^2)) =
      (Real.exp (2*b-u) - Real.exp (2*a-u))/(8*(Real.sinh h)^2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_div]
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ ↦ Real.exp (2*r-u)/2) (Real.exp (2*t-u)) t := by
    convert (((hasDerivAt_id t).const_mul 2).sub_const u).exp.div_const 2 using 1
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((show Continuous (fun t : ℝ ↦ Real.exp (2*t-u)) by fun_prop).intervalIntegrable _ _)]
  ring

/-- The bilateral exponential tilt integrates to an even hyperbolic sine
on the overlap of the two boxes. -/
theorem pairedHead_eq {h : ℝ} (_hh : 0 < h) (u : ℝ) :
    pairedHead h u = Real.sinh (max (2*h-|u|) 0)/(4*(Real.sinh h)^2) := by
  rw [overlap_formula]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, max_eq_right (by linarith : -h ≤ u-h),
      min_eq_left (by linarith : h ≤ u+h)]
    by_cases hov : u-h ≤ h
    · rw [max_eq_left (by linarith), integral_exp_overlap hov, Real.sinh_eq (2*h-u)]
      rw [show 2*(u-h)-u = -(2*h-u) by ring]
      ring
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hov), max_eq_right (by linarith : 2*h-u ≤ 0)]
  · rw [abs_of_neg hu, max_eq_left (by linarith : u-h ≤ -h),
      min_eq_right (by linarith : u+h ≤ h)]
    by_cases hov : -h ≤ u+h
    · rw [max_eq_left (by linarith), integral_exp_overlap hov, Real.sinh_eq (2*h - -u)]
      rw [show 2*(u+h)-u = 2*h - -u by ring, show 2*(-h)-u = -(2*h - -u) by ring]
      ring
    · rw [max_eq_right (by linarith : 2*h - -u ≤ 0)]
      simp [Icc_eq_empty_of_lt (lt_of_not_ge hov)]

theorem pairedHead_continuous {h : ℝ} (hh : 0 < h) : Continuous (pairedHead h) := by
  simp_rw [show pairedHead h = fun u ↦ _ from funext (pairedHead_eq hh)]
  fun_prop

theorem pairedHead_support {h : ℝ} (hh : 0 < h) :
    Function.support (pairedHead h) ⊆ Icc (-(2*h)) (2*h) := by
  intro u hu
  change pairedHead h u ≠ 0 at hu
  have hlt : |u| < 2*h := by
    by_contra! hn
    exact hu (by rw [pairedHead_eq hh, max_eq_right (by linarith), Real.sinh_zero, zero_div])
  exact abs_le.mp hlt.le

theorem pairedHead_nonneg {h : ℝ} (hh : 0 < h) (u : ℝ) : 0 ≤ pairedHead h u := by
  rw [pairedHead_eq hh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (le_max_right _ _)) (by positivity)

theorem pairedHead_le_center {h : ℝ} (hh : 0 < h) (u : ℝ) : pairedHead h u ≤ pairedHead h 0 := by
  simp only [pairedHead_eq hh, abs_zero, sub_zero, max_eq_left (by positivity : 0 ≤ 2*h)]
  exact div_le_div_of_nonneg_right (Real.sinh_le_sinh.mpr
    (max_le (by linarith [abs_nonneg u]) (by positivity))) (by positivity)

theorem pairedHead_even {h : ℝ} (hh : 0 < h) (u : ℝ) : pairedHead h (-u) = pairedHead h u := by
  simp only [pairedHead_eq hh, abs_neg]

/-- A symmetric interval of radius 2h-s contributes at layer s>0. -/
def headLayer (h u : ℝ) (s : ℝ) : ℝ :=
  (Ioc 0 (2*h-|u|)).indicator (fun r : ℝ ↦ Real.cosh r / (4*(Real.sinh h)^2)) s

theorem headLayer_integrable (h u : ℝ) : Integrable (headLayer h u) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact (show Continuous (fun r : ℝ ↦ Real.cosh r / (4*(Real.sinh h)^2)) by
    fun_prop).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem pairedHead_eq_integral_layer {h : ℝ} (hh : 0 < h) (u : ℝ) :
    pairedHead h u = ∫ s, headLayer h u s := by
  unfold headLayer
  rw [pairedHead_eq hh, integral_indicator measurableSet_Ioc]
  by_cases ha : 0 ≤ 2*h-|u|
  · rw [max_eq_left ha, ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_div,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sinh t)
        (Real.continuous_cosh.intervalIntegrable _ _), Real.sinh_zero, sub_zero]
  · simp [max_eq_right (le_of_not_ge ha), Ioc_eq_empty (not_lt_of_ge (le_of_not_ge ha))]

end CompactDualHeight

#print axioms CompactDualHeight.pairedHead_eq
#print axioms CompactDualHeight.pairedHead_continuous
#print axioms CompactDualHeight.pairedHead_support
#print axioms CompactDualHeight.pairedHead_eq_integral_layer
