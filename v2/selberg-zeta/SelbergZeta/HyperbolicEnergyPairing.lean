import SelbergZeta.HyperbolicEnergyInvariant

/-! The bilinear Dirichlet density transforms with the hyperbolic area
factor under an actual subgroup Möbius transformation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open UpperHalfPlane Set
open scoped ContDiff

namespace SelbergZeta

def complexDifferentialPairing (A B : ℂ →L[ℝ] ℂ) : ℂ :=
  A 1 * B 1 + A Complex.I * B Complex.I

theorem realCLM_apply_complex (A : ℂ →L[ℝ] ℂ) (z : ℂ) :
    A z = (z.re : ℂ) * A 1 + (z.im : ℂ) * A Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  simp only [Complex.real_smul]

theorem complexDifferentialPairing_mul (A B : ℂ →L[ℝ] ℂ) (c : ℂ) :
    A c * B c + A (Complex.I * c) * B (Complex.I * c) =
      (Complex.normSq c : ℂ) * complexDifferentialPairing A B := by
  rw [realCLM_apply_complex A c, realCLM_apply_complex B c,
    realCLM_apply_complex A (Complex.I * c), realCLM_apply_complex B (Complex.I * c)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, Complex.ofReal_neg,
    Complex.normSq_apply, Complex.ofReal_add, Complex.ofReal_mul, complexDifferentialPairing]
  ring

theorem hyperbolic_smulFDeriv_specialLinear_apply
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z v : ℂ) :
    UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ g) z v =
      v * (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2)⁻¹ := by
  simp [UpperHalfPlane.smulFDeriv, UpperHalfPlane.σ, smul_eq_mul]

theorem complexDifferentialPairing_smulFDeriv
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) (A B : ℂ →L[ℝ] ℂ) :
    (z.im : ℂ) ^ 2 * complexDifferentialPairing
      (A.comp (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ g) z))
      (B.comp (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ g) z)) =
      ((g • z).im : ℂ) ^ 2 * complexDifferentialPairing A B := by
  let c := (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2)⁻¹
  have hn : ‖c‖ = (g • z).im / z.im := by
    have h := hyperbolic_smulFDeriv_norm (Matrix.SpecialLinearGroup.mapGL ℝ g) z 1
    simpa only [hyperbolic_smulFDeriv_specialLinear_apply, one_mul, norm_one, mul_one] using h
  have he : (z.im : ℂ) ^ 2 * (Complex.normSq c : ℂ) = ((g • z).im : ℂ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hn, Complex.ofReal_pow, Complex.ofReal_div]
    have hz : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    field_simp
  change (z.im : ℂ) ^ 2 *
    (A ((UpperHalfPlane.smulFDeriv _ _) 1) * B ((UpperHalfPlane.smulFDeriv _ _) 1) +
      A ((UpperHalfPlane.smulFDeriv _ _) Complex.I) * B ((UpperHalfPlane.smulFDeriv _ _) Complex.I)) = _
  simp only [hyperbolic_smulFDeriv_specialLinear_apply, one_mul]
  rw [complexDifferentialPairing_mul, ← mul_assoc, he]

end SelbergZeta
