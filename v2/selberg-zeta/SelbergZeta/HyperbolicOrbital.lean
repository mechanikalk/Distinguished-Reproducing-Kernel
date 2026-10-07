import SelbergZeta.HyperbolicIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The hyperbolic orbital calculation in dilation coordinates. The kernel uses
Selberg's point-pair variable |z-w|²/(im z im w), without the alternative factor
of four. The strip integral is evaluated by actual changes of variables.
Conjugacy classification and identification of the cyclic centralizer in a
geometric quotient are separate obligations.
-/

noncomputable section

open MeasureTheory UpperHalfPlane
open scoped Interval

namespace SelbergZeta

/-- The nonsingular real-line form of the Abel transform. -/
def radialAbel (Φ : ℝ → ℂ) (v : ℝ) : ℂ := ∫ t : ℝ, Φ (v + t ^ 2)

theorem pointPairVariable_dilation (a : {a : ℝ // 0 < a}) (z : ℍ) :
    pointPairVariable z (a • z) =
      ((a : ℝ) - 1) ^ 2 / a * (1 + (z.re / z.im) ^ 2) := by
  rw [pointPairVariable, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, coe_pos_real_smul,
    Complex.smul_re, Complex.smul_im, pos_real_im, smul_eq_mul, coe_re, coe_im]
  field_simp [a.2.ne', z.im_ne_zero]
  ring

theorem radial_dilation_row_integral (Φ : ℝ → ℂ) {q y : ℝ}
    (hq : 0 < q) (hy : 0 < y) :
    (∫ x : ℝ, Φ (q ^ 2 * (1 + (x / y) ^ 2))) = (y / q) • radialAbel Φ (q ^ 2) := by
  have he (x : ℝ) : q ^ 2 * (1 + (x / y) ^ 2) = q ^ 2 + (q / y * x) ^ 2 := by ring
  simp_rw [he]
  rw [Measure.integral_comp_mul_left (fun t ↦ Φ (q ^ 2 + t ^ 2)) (q / y),
    inv_div, abs_of_pos (div_pos hy hq)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the dilation strip integral, including the hyperbolic density. -/
theorem hyperbolic_strip_integral (Φ : ℝ → ℂ) {q : ℝ} (hq : 0 < q) (L : ℝ) :
    (∫ y in (1 : ℝ)..Real.exp L, ∫ x : ℝ,
      (y ^ 2)⁻¹ • Φ (q ^ 2 * (1 + (x / y) ^ 2))) =
      (L / q) • radialAbel Φ (q ^ 2) := by
  have he : (∫ y in (1 : ℝ)..Real.exp L, ∫ x : ℝ,
      (y ^ 2)⁻¹ • Φ (q ^ 2 * (1 + (x / y) ^ 2))) =
      ∫ y in (1 : ℝ)..Real.exp L, y⁻¹ • (q⁻¹ • radialAbel Φ (q ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hypos : 0 < y := lt_of_lt_of_le
      (lt_min (by norm_num) (Real.exp_pos L)) hy.1
    dsimp only
    rw [integral_smul (y ^ 2)⁻¹ (fun x : ℝ ↦ Φ (q ^ 2 * (1 + (x / y) ^ 2))),
      radial_dilation_row_integral Φ hq hypos,
      smul_smul, smul_smul]
    congr 1
    field_simp
  rw [he, intervalIntegral.integral_smul_const (fun y : ℝ ↦ y⁻¹)
    (q⁻¹ • radialAbel Φ (q ^ 2)), integral_inv_of_pos (by norm_num)
    (Real.exp_pos L), div_one, Real.log_exp, smul_smul, div_eq_mul_inv]

end SelbergZeta
