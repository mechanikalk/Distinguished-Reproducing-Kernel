/-
Copyright (c) 2022 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in MATHLIB-LICENSE.
Authors: David Loeffler
Adapted for Lean 4.29.1 from mathlib4 commit 4e3e35e1776720305136144319b8f5a7b9501796.
-/
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Tactic

open MeasureTheory Filter Complex Set Module
open scoped Topology Real FourierTransform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For `0 < x`, the character `t ↦ x ^ (t * I)` of `ℝ` is `t ↦ 𝐞 (t * log x / (2 * π))`. -/
theorem Real.fourierChar_mul_log_div_two_pi {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (𝐞 (t * Real.log x / (2 * π)) : ℂ) = (x : ℂ) ^ (t * I) := by
  rw [Real.fourierChar_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le]
  congr 1
  push_cast
  field

/-- The Riemann-Lebesgue lemma for functions on `ℝ`, in multiplicative form: the integrals
`∫ t, x ^ (t * I) • f t` tend to `0` as `x → ∞`. -/
theorem Real.tendsto_integral_cpow_mul_I_smul_atTop (f : ℝ → E) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (x : ℂ) ^ (t * I) • f t) atTop (𝓝 0) := by
  have h : Tendsto (fun x ↦ -(log x / (2 * π))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_log_atTop.atTop_div_const (by positivity))).mono_right atBot_le_cocompact
  refine ((zero_at_infty_fourier f).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, fourier_real_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [← mul_div_assoc, Circle.smul_def, fourierChar_mul_log_div_two_pi hx]


#print axioms Real.fourierChar_mul_log_div_two_pi
#print axioms Real.tendsto_integral_cpow_mul_I_smul_atTop
