import SelbergZeta.AbelTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The real integral occurring in the modular Eisenstein constant term. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Complex

namespace SelbergZeta

def eisensteinRealKernel (s : ℂ) (x : ℝ) : ℂ := ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s)

def squareFraction (x : ℝ) : ℝ := x ^ 2 / (1 + x ^ 2)

theorem squareFraction_image : squareFraction '' Ioi 0 = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change 0 < x at hx
    constructor
    · exact div_pos (sq_pos_of_pos hx) (by positivity)
    · exact (div_lt_one (by positivity)).mpr (by linarith)
  · intro hy
    have hp : 0 < y / (1 - y) := div_pos hy.1 (sub_pos.mpr hy.2)
    refine ⟨Real.sqrt (y / (1 - y)), Real.sqrt_pos.mpr hp, ?_⟩
    rw [squareFraction, Real.sq_sqrt hp.le]
    field_simp [sub_ne_zero.mpr (ne_of_gt hy.2)]
    ring

theorem squareFraction_injOn : InjOn squareFraction (Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  have hxy := (div_eq_div_iff (by positivity : 1 + x ^ 2 ≠ 0)
    (by positivity : 1 + y ^ 2 ≠ 0)).mp h
  nlinarith

theorem hasDerivAt_squareFraction (x : ℝ) :
    HasDerivAt squareFraction (2 * x / (1 + x ^ 2) ^ 2) x := by
  convert (((hasDerivAt_id x).pow 2).div
    (((hasDerivAt_id x).pow 2).const_add 1) (by dsimp; positivity)) using 1
  congr 1
  dsimp
  ring

theorem eisenstein_beta_substitution (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (2 * x / (1 + x ^ 2) ^ 2) •
      ((squareFraction x : ℂ) ^ ((1 / 2 : ℂ) - 1) *
        (1 - (squareFraction x : ℂ)) ^ (s - 1 / 2 - 1)) =
      (2 : ℝ) • eisensteinRealKernel s x := by
  have hq : 0 < 1 + x ^ 2 := by positivity
  have hqc : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  have hqc' : 1 + (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hqc
  have harg : (((1 + x ^ 2 : ℝ) : ℂ)).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hq.le]
    exact Real.pi_ne_zero.symm
  have hsquare : ((x ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) = (x : ℂ)⁻¹ := by
    rw [show (1 / 2 : ℂ) - 1 = -(2⁻¹) by ring, cpow_neg, ofReal_pow,
      sq_cpow_two_inv (by simpa using hx)]
  have hone : 1 - (squareFraction x : ℂ) = ((1 + x ^ 2 : ℝ) : ℂ)⁻¹ := by
    unfold squareFraction
    push_cast
    field_simp [hqc']
    ring
  rw [hone, inv_cpow _ _ harg]
  have hfrac : (squareFraction x : ℂ) ^ ((1 / 2 : ℂ) - 1) =
      (x : ℂ)⁻¹ * ((1 + x ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    unfold squareFraction
    rw [div_eq_mul_inv, ofReal_mul,
      mul_cpow_ofReal_nonneg (sq_nonneg x) (inv_nonneg.mpr hq.le), hsquare,
      ofReal_inv, inv_cpow _ _ harg]
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by ring, cpow_neg, inv_inv]
  rw [hfrac, real_smul, real_smul, ← cpow_neg, eisensteinRealKernel]
  have hp : ((1 + x ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      ((1 + x ^ 2 : ℝ) : ℂ) ^ (-(s - 1 / 2 - 1)) =
      ((1 + x ^ 2 : ℝ) : ℂ) ^ 2 * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s) := by
    rw [← cpow_add _ _ hqc, ← cpow_two, ← cpow_add _ _ hqc]
    congr 1
    ring
  push_cast
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  calc
    _ = (2 * (x : ℂ) / ((1 + x ^ 2 : ℝ) : ℂ) ^ 2) * (x : ℂ)⁻¹ *
        (((1 + x ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          ((1 + x ^ 2 : ℝ) : ℂ) ^ (-(s - 1 / 2 - 1))) := by push_cast; ring
    _ = _ := by rw [hp]; field_simp; push_cast; rfl

theorem integrable_eisensteinRealKernel {s : ℂ} (hs : 1 / 2 < s.re) :
    Integrable (eisensteinRealKernel s) := by
  have hi := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (r := 2 * s.re) (by simpa using (show 1 < 2 * s.re by linarith))
  apply hi.mono'
  · apply Continuous.aestronglyMeasurable
    apply Continuous.cpow (by fun_prop) continuous_const
    intro x
    exact Or.inl (by simpa only [← ofReal_pow, ofReal_re] using
      (show 0 < 1 + x ^ 2 by positivity))
  · filter_upwards [] with x
    rw [eisensteinRealKernel, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    simp only [Real.norm_eq_abs, sq_abs]
    convert le_refl ((1 + x ^ 2) ^ (-s.re)) using 1
    congr 1
    ring

theorem integral_eisensteinRealKernel_eq_beta {s : ℂ} (hs : 1 / 2 < s.re) :
    (∫ x : ℝ, eisensteinRealKernel s x) = betaIntegral (1 / 2) (s - 1 / 2) := by
  rw [betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← squareFraction_image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ (hasDerivAt_squareFraction x).hasDerivWithinAt) squareFraction_injOn]
  rw [integral_even_eq_two_Ioi (integrable_eisensteinRealKernel hs)
    (fun x ↦ by simp [eisensteinRealKernel]), ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  dsimp only
  rw [abs_of_pos (by positivity : 0 < 2 * x / (1 + x ^ 2) ^ 2)]
  exact (eisenstein_beta_substitution s hx).symm

theorem integral_eisensteinRealKernel {s : ℂ} (hs : 1 / 2 < s.re) :
    (∫ x : ℝ, eisensteinRealKernel s x) = Gammaℝ (2 * s - 1) / Gammaℝ (2 * s) := by
  rw [integral_eisensteinRealKernel_eq_beta hs,
    betaIntegral_eq_Gamma_mul_div (1 / 2) (s - 1 / 2)
      (by norm_num) (by simp only [sub_re, div_ofNat_re, one_re]; linarith),
    show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring, Gamma_one_half_eq,
    Gammaℝ_def, Gammaℝ_def,
    show (2 * s - 1) / 2 = s - 1 / 2 by ring,
    show 2 * s / 2 = s by ring,
    mul_div_mul_comm, ← cpow_sub _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero),
    show -(2 * s - 1) / 2 - -(2 * s) / 2 = (1 / 2 : ℂ) by ring]
  ring

end SelbergZeta
