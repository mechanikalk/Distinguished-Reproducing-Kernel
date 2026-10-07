import SelbergZeta.EisensteinIntegral
import SelbergZeta.ModularEisenstein

/-! The actual Eisenstein summand in cusp coordinates, and the integral of its
real-line kernel. The change of height supplies the power y^(1-s). -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Complex UpperHalfPlane Matrix

namespace SelbergZeta

def cuspPoint (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩

def eisensteinCuspKernel (s : ℂ) (y x : ℝ) : ℂ :=
  (y : ℂ) ^ (-s) * eisensteinRealKernel s (x / y)

theorem integrable_eisensteinCuspKernel {s : ℂ} (hs : 1 / 2 < s.re)
    {y : ℝ} (hy : 0 < y) : Integrable (eisensteinCuspKernel s y) :=
  ((integrable_eisensteinRealKernel hs).comp_div hy.ne').const_mul _

theorem integral_eisensteinCuspKernel {s : ℂ} (hs : 1 / 2 < s.re)
    {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, eisensteinCuspKernel s y x) =
      (y : ℂ) ^ (1 - s) * (Gammaℝ (2 * s - 1) / Gammaℝ (2 * s)) := by
  unfold eisensteinCuspKernel
  rw [integral_const_mul, Measure.integral_comp_div,
    abs_of_pos hy, real_smul, integral_eisensteinRealKernel hs, ← mul_assoc]
  congr 1
  calc
    _ = (y : ℂ) ^ (-s) * (y : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
    _ = _ := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hy.ne')]
      congr 1
      ring

theorem ofReal_inv_cpow {u : ℝ} (hu : 0 < u) (s : ℂ) :
    ((u⁻¹ : ℝ) : ℂ) ^ s = (u : ℂ) ^ (-s) := by
  rw [ofReal_inv, inv_cpow _ _ (by
    rw [arg_ofReal_of_nonneg hu.le]
    exact Real.pi_ne_zero.symm), cpow_neg]

theorem modularEisensteinSummand_cusp (s : ℂ) {c : ℤ} (hc : 0 < c)
    (d : ℤ) (x y : ℝ) (hy : 0 < y) :
    modularEisensteinSummand s ![c, d] (cuspPoint x y hy) =
      (c : ℂ) ^ (-(2 * s)) * eisensteinCuspKernel s y (x + d / c) := by
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hq : 0 < 1 + ((x + (d : ℝ) / c) / y) ^ 2 := by positivity
  have hheight : modularEisensteinHeight ![c, d] (cuspPoint x y hy) =
      ((c : ℝ)⁻¹ * (c : ℝ)⁻¹) *
        (y⁻¹ * (1 + ((x + (d : ℝ) / c) / y) ^ 2)⁻¹) := by
    rw [modularEisensteinHeight, ← normSq_eq_norm_sq, normSq_apply]
    simp only [cuspPoint, cons_val_zero, cons_val_one, coe_mk,
      mul_re, mul_im, add_re, add_im, intCast_re, intCast_im, zero_mul,
      sub_zero, add_zero]
    change y / _ = _
    field_simp
    ring
  rw [modularEisensteinSummand, hheight, ofReal_mul,
    mul_cpow_ofReal_nonneg (by positivity) (by positivity), ofReal_mul,
    mul_cpow_ofReal_nonneg (by positivity) (by positivity), ofReal_mul,
    mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    ofReal_inv_cpow hcr, ofReal_inv_cpow hy, ofReal_inv_cpow hq,
    ← cpow_add _ _ (ofReal_ne_zero.mpr hcr.ne')]
  simp only [ofReal_intCast, show -s + -s = -(2 * s) by ring]
  rfl

end SelbergZeta
