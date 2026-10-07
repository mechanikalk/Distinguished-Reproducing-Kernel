import SelbergZeta.SphericalTransform
import SelbergZeta.CyclicOrbital

/-! Height powers are eigenfunctions of actual hyperbolic radial integral
operators, with eigenvalue equal to Selberg's Fourier-Abel transform. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory UpperHalfPlane Matrix Set

namespace SelbergZeta

def heightAffineMatrix (z : ℍ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![z.im, z.re; 0, 1]
    (by simpa using z.im_ne_zero)

theorem heightAffineMatrix_smul (z w : ℍ) :
    heightAffineMatrix z • w =
      z.re +ᵥ ((⟨z.im, z.im_pos⟩ : {r : ℝ // 0 < r}) • w) := by
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (by
    simpa [heightAffineMatrix, GeneralLinearGroup.det] using z.im_pos)]
  simp [heightAffineMatrix, num, denom, coe_vadd, coe_pos_real_smul,
    Complex.real_smul, add_comm]

theorem heightAffineMatrix_smul_I (z : ℍ) : heightAffineMatrix z • UpperHalfPlane.I = z := by
  rw [heightAffineMatrix_smul]
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [coe_vadd, coe_pos_real_smul, Complex.real_smul]

theorem heightAffineMatrix_im (z w : ℍ) : (heightAffineMatrix z • w).im = z.im * w.im := by
  rw [heightAffineMatrix_smul]
  simp

theorem pointPairVariable_heightAffineMatrix (z u v : ℍ) :
    pointPairVariable (heightAffineMatrix z • u) (heightAffineMatrix z • v) =
      pointPairVariable u v := by
  simp only [pointPairVariable_eq_cosh, heightAffineMatrix_smul,
    (isometry_real_vadd z.re).dist_eq,
    (isometry_pos_mul (⟨z.im, z.im_pos⟩ : {r : ℝ // 0 < r})).dist_eq]

theorem radial_height_transport (Φ : ℝ → ℂ) (s : ℂ) (z : ℍ) :
    (∫ w : ℍ, Φ (pointPairVariable z w) * (w.im : ℂ) ^ s) =
      (z.im : ℂ) ^ s *
        ∫ w : ℍ, Φ (pointPairVariable UpperHalfPlane.I w) * (w.im : ℂ) ^ s := by
  have ht := integral_smul_eq_self (μ := volume)
    (fun w : ℍ ↦ Φ (pointPairVariable z w) * (w.im : ℂ) ^ s)
    (g := heightAffineMatrix z)
  rw [← ht]
  have hp (w : ℍ) : pointPairVariable z (heightAffineMatrix z • w) =
      pointPairVariable UpperHalfPlane.I w := by
    conv_lhs => arg 1; rw [← heightAffineMatrix_smul_I z]
    exact pointPairVariable_heightAffineMatrix z _ _
  simp_rw [hp, heightAffineMatrix_im, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg z.im_pos.le (im_pos _).le]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  ring

/-- The multiplier h(r) is derived by integration, with all normalization
factors fixed. The remaining trace-formula spectral step is on the quotient. -/
theorem radial_heightPower_eigenfunction (Φ : ℝ → ℂ) (r : ℂ)
    (hi : IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ •
      (Φ ((p.1 ^ 2 + (p.2 - 1) ^ 2) / p.2) * (p.2 : ℂ) ^ (1 / 2 + Complex.I * r)))
      (univ ×ˢ Ioi 0) volume)
    (hA : ∀ y : ℝ, 0 < y →
      Integrable (fun x : ℝ ↦ Φ ((y - 1) ^ 2 / y + x ^ 2))) (z : ℍ) :
    integralOperator volume (fun u v : ℍ ↦ Φ (pointPairVariable u v))
      (fun w : ℍ ↦ (w.im : ℂ) ^ (1 / 2 + Complex.I * r)) z =
      selbergTransformH Φ r * (z.im : ℂ) ^ (1 / 2 + Complex.I * r) := by
  rw [integralOperator, radial_height_transport Φ,
    radial_spectral_multiplier_at_I Φ r hi hA, mul_comm]

end SelbergZeta
