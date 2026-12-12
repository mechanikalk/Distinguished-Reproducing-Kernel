import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Real-strip nonvanishing from Mathlib's convergent theta-Mellin integral.
This file has no compact-dual or spectral-realization hypotheses. -/

noncomputable section

namespace CompactDualRoot

open MeasureTheory Set HurwitzZeta

private abbrev thetaPair := hurwitzEvenFEPair 0

private theorem theta_sub_one_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ cosKernel 0 x - 1 := by
  have h := hasSum_nat_cosKernel₀ 0 hx
  exact h.nonneg (fun n => by simp; positivity)

private theorem modified_theta_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ (thetaPair.f_modif x).re := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · rw [WeakFEPair.f_modif, Pi.add_apply,
      indicator_of_notMem (notMem_Ioi.mpr hlt.le), zero_add,
      indicator_of_mem (show x ∈ Ioo 0 1 from ⟨hx, hlt⟩)]
    simp only [thetaPair, hurwitzEvenFEPair, Function.comp_apply, one_mul,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re]
    rw [evenKernel_functional_equation, Real.rpow_neg hx.le, one_div]
    nlinarith [mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hx.le (1 / 2 : ℝ)))
      (theta_sub_one_nonneg (one_div_pos.mpr hx))]
  · simp [WeakFEPair.f_modif]
  · simpa [WeakFEPair.f_modif, hgt, not_lt_of_ge hgt.le, thetaPair,
      hurwitzEvenFEPair, evenKernel_eq_cosKernel_of_zero] using theta_sub_one_nonneg hx

private def thetaIntegrand (s x : ℝ) : ℂ :=
  (x : ℂ) ^ ((s : ℂ) / 2 - 1) * thetaPair.f_modif x

private theorem thetaIntegrand_re (s : ℝ) {x : ℝ} (hx : 0 < x) :
    (thetaIntegrand s x).re = x ^ (s / 2 - 1) * (thetaPair.f_modif x).re := by
  have hexp : (s : ℂ) / 2 - 1 = ((s / 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [thetaIntegrand, hexp, ← Complex.ofReal_cpow hx.le]
  simp [Complex.mul_re]

private theorem thetaIntegrand_integrable (s : ℝ) :
    IntegrableOn (thetaIntegrand s) (Ioi 0) := by
  exact (thetaPair.toStrongFEPair.hasMellin ((s : ℂ) / 2)).1

private theorem completed_re_eq_integral (s : ℝ) :
    (completedRiemannZeta₀ s).re =
      (∫ x : ℝ in Ioi 0, (thetaIntegrand s x).re) / 2 := by
  change ((∫ x : ℝ in Ioi 0, thetaIntegrand s x) / 2).re = _
  rw [Complex.div_ofNat_re]
  exact congrArg (fun t : ℝ => t / 2) (integral_re (thetaIntegrand_integrable s)).symm

private theorem thetaIntegrand_re_bound {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {x : ℝ} (hx : 0 < x) :
    (thetaIntegrand s x).re ≤ (thetaIntegrand 0 x).re + (thetaIntegrand 1 x).re := by
  rw [thetaIntegrand_re s hx, thetaIntegrand_re 0 hx, thetaIntegrand_re 1 hx,
    ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (modified_theta_nonneg hx)
  by_cases h : x ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))

theorem completedZeta0_real_strip_bound {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (completedRiemannZeta₀ s).re ≤ 2 * (completedRiemannZeta₀ 1).re := by
  have hi := integral_mono_ae (thetaIntegrand_integrable s).re
    ((thetaIntegrand_integrable 0).re.add (thetaIntegrand_integrable 1).re)
    (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx => thetaIntegrand_re_bound hs0 hs1 hx)
  simp only [Pi.add_apply] at hi
  rw [integral_add (thetaIntegrand_integrable 0).re (thetaIntegrand_integrable 1).re] at hi
  simp only [RCLike.re_eq_complex_re] at hi
  have hzero : completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1 := by
    simpa using completedRiemannZeta₀_one_sub 1
  have h0 := completed_re_eq_integral 0
  have h1 := completed_re_eq_integral 1
  have hs := completed_re_eq_integral s
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h0 h1
  rw [hzero] at h0
  linarith

private theorem completedZeta0_one_lt_one : (completedRiemannZeta₀ 1).re < 1 := by
  have hgamma : Real.eulerMascheroniConstant < 1 :=
    Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
  have hlog : 1 < Real.log (4 * Real.pi) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact (lt_trans Real.exp_one_lt_d9 (by norm_num)).trans_le
      (mul_le_mul_of_nonneg_left Real.two_le_pi (by norm_num))
  rw [completedRiemannZeta₀_one]
  have heq : (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, ← Complex.ofReal_log (by positivity : 0 ≤ 4 * Real.pi)]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re,
    Complex.ofReal_re, Complex.one_re]
  linarith

/-- There are no real zeta zeros between zero and one. The bound uses the
convergent theta integral, not an assumed zero-free region. -/
theorem zeta_real_strip_ne_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    riemannZeta (s : ℂ) ≠ 0 := by
  intro hz
  have hsz : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  rw [riemannZeta_def_of_ne_zero hsz] at hz
  have hc : completedRiemannZeta (s : ℂ) = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hs0)
  have hbound : (completedRiemannZeta₀ (s : ℂ)).re < 2 := by
    have := completedZeta0_real_strip_bound hs0.le hs1.le
    linarith [completedZeta0_one_lt_one]
  have hrec0 : 1 < 1 / s := (lt_div_iff₀ hs0).mpr (by simpa using hs1)
  have hrec1 : 1 < 1 / (1 - s) :=
    (lt_div_iff₀ (sub_pos.mpr hs1)).mpr (by linarith)
  have hf := congrArg Complex.re (completedRiemannZeta_eq (s : ℂ))
  rw [hc] at hf
  have hdiv : (1 : ℂ) / s = ((1 / s : ℝ) : ℂ) := by push_cast; rfl
  have hdiv1 : (1 : ℂ) / (1 - s) = ((1 / (1 - s) : ℝ) : ℂ) := by push_cast; rfl
  rw [hdiv, hdiv1] at hf
  simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hf
  linarith

end CompactDualRoot

#print axioms CompactDualRoot.zeta_real_strip_ne_zero
