import SelbergZeta.HyperbolicTerm

/-! The radial-kernel multiplier on height powers at i, with Selberg's Abel and
Fourier normalizations. This is an actual upper-half-plane integral calculation.
It does not construct the automorphic Laplace spectrum. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory UpperHalfPlane Set

namespace SelbergZeta

def selbergTransformH (Φ : ℝ → ℂ) (r : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * r * (t : ℂ)) * selbergTransformG Φ t

theorem hyperbolic_integral_coordinates (F : ℂ → ℂ)
    (hi : IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ •
      F (Complex.measurableEquivRealProd.symm p)) (univ ×ˢ Ioi 0) volume) :
    (∫ z : ℍ, F (z : ℂ)) =
      ∫ y in Ioi (0 : ℝ), ∫ x : ℝ, (y ^ 2)⁻¹ •
        F (Complex.measurableEquivRealProd.symm (x, y)) := by
  have ht := hyperbolic_setIntegral_coe F MeasurableSet.univ
  rw [setIntegral_univ, image_univ, UpperHalfPlane.range_coe] at ht
  rw [ht]
  have hm := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ • F (Complex.measurableEquivRealProd.symm p))
    (univ ×ˢ Ioi 0)
  have hs : Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioi 0) =
      upperHalfPlaneSet := by ext z; simp
  rw [hs] at hm
  have he (w : ℂ) : Complex.measurableEquivRealProd.symm (w.re, w.im) = w := rfl
  simp only [Complex.measurableEquivRealProd_apply, he] at hm
  rw [hm]
  change (∫ p in univ ×ˢ Ioi 0, (p.2 ^ 2)⁻¹ •
    F (Complex.measurableEquivRealProd.symm p) ∂volume.prod volume) = _
  change IntegrableOn _ _ (volume.prod volume) at hi
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hi
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact integral_prod_symm _ hi

theorem radial_height_row_integral (Φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y)
    (hA : Integrable (fun x : ℝ ↦ Φ ((y - 1) ^ 2 / y + x ^ 2))) :
    (∫ x : ℝ, Φ ((x ^ 2 + (y - 1) ^ 2) / y)) =
      Real.sqrt y • abelTransform Φ ((y - 1) ^ 2 / y) := by
  have he (x : ℝ) : (x ^ 2 + (y - 1) ^ 2) / y =
      (y - 1) ^ 2 / y + (x / Real.sqrt y) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hy.le]
    ring
  simp_rw [he]
  rw [Measure.integral_comp_div (fun x ↦ Φ ((y - 1) ^ 2 / y + x ^ 2)) (Real.sqrt y),
    abs_of_nonneg (Real.sqrt_nonneg y),
    abelTransform_eq_radialAbel Φ _ hA]
  rfl

theorem integral_positive_exp_substitution (f : ℝ → ℂ) :
    (∫ y in Ioi (0 : ℝ), f y) = ∫ t : ℝ, Real.exp t • f (Real.exp t) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn f
  simpa only [image_univ, Real.range_exp, setIntegral_univ,
    abs_of_pos (Real.exp_pos _)] using h

theorem spherical_exp_coefficient (s : ℂ) (t : ℝ) :
    (Real.exp t : ℂ) * ((Real.exp t : ℂ) ^ 2)⁻¹ *
        (Real.sqrt (Real.exp t) : ℂ) * (Real.exp t : ℂ) ^ s =
      Complex.exp ((s - 1 / 2) * (t : ℂ)) := by
  have he : (Real.exp t : ℂ) ^ s = Complex.exp ((t : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  calc
    _ = ((Real.sqrt (Real.exp t) : ℂ) / (Real.exp t : ℂ)) * (Real.exp t : ℂ) ^ s := by
      field_simp
    _ = _ := by
      rw [he, ← Real.exp_half, Complex.ofReal_exp, Complex.ofReal_exp,
        ← Complex.exp_sub, ← Complex.exp_add]
      congr 1
      push_cast
      ring

/-- Evaluation of the radial integral on y^s at i. Integrability concerns the
original kernel and its Abel rows, rather than the asserted transform value. -/
theorem radial_height_multiplier_at_I (Φ : ℝ → ℂ) (s : ℂ)
    (hi : IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ •
      (Φ ((p.1 ^ 2 + (p.2 - 1) ^ 2) / p.2) * (p.2 : ℂ) ^ s))
      (univ ×ˢ Ioi 0) volume)
    (hA : ∀ y : ℝ, 0 < y →
      Integrable (fun x : ℝ ↦ Φ ((y - 1) ^ 2 / y + x ^ 2))) :
    (∫ z : ℍ, Φ (pointPairVariable UpperHalfPlane.I z) * (z.im : ℂ) ^ s) =
      ∫ t : ℝ, Complex.exp ((s - 1 / 2) * (t : ℂ)) * selbergTransformG Φ t := by
  have hp (z : ℍ) : pointPairVariable UpperHalfPlane.I z =
      (z.re ^ 2 + (z.im - 1) ^ 2) / z.im := by
    rw [pointPairVariable, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [coe_I, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im, coe_re, coe_im, UpperHalfPlane.I_im]
    ring
  simp_rw [hp]
  change (∫ z : ℍ, Φ (((z : ℂ).re ^ 2 + ((z : ℂ).im - 1) ^ 2) / (z : ℂ).im) *
    ((z : ℂ).im : ℂ) ^ s) = _
  rw [hyperbolic_integral_coordinates (fun z : ℂ ↦
    Φ ((z.re ^ 2 + (z.im - 1) ^ 2) / z.im) * (z.im : ℂ) ^ s) hi]
  change (∫ y in Ioi (0 : ℝ), ∫ x : ℝ,
    (y ^ 2)⁻¹ • (Φ ((x ^ 2 + (y - 1) ^ 2) / y) * (y : ℂ) ^ s)) = _
  have hr : (∫ y in Ioi (0 : ℝ), ∫ x : ℝ,
      (y ^ 2)⁻¹ • (Φ ((x ^ 2 + (y - 1) ^ 2) / y) * (y : ℂ) ^ s)) =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ •
        ((Real.sqrt y • abelTransform Φ ((y - 1) ^ 2 / y)) * (y : ℂ) ^ s) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [integral_smul, integral_mul_const, radial_height_row_integral Φ hy (hA y hy)]
  rw [hr, integral_positive_exp_substitution]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [hyperbolicOffset_dilation]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  have hc := spherical_exp_coefficient s t
  change _ = Complex.exp ((s - 1 / 2) * (t : ℂ)) * abelTransform Φ (hyperbolicOffset t)
  rw [← hc]
  ring

theorem radial_spectral_multiplier_at_I (Φ : ℝ → ℂ) (r : ℂ)
    (hi : IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ •
      (Φ ((p.1 ^ 2 + (p.2 - 1) ^ 2) / p.2) * (p.2 : ℂ) ^ (1 / 2 + Complex.I * r)))
      (univ ×ˢ Ioi 0) volume)
    (hA : ∀ y : ℝ, 0 < y →
      Integrable (fun x : ℝ ↦ Φ ((y - 1) ^ 2 / y + x ^ 2))) :
    (∫ z : ℍ, Φ (pointPairVariable UpperHalfPlane.I z) *
      (z.im : ℂ) ^ (1 / 2 + Complex.I * r)) = selbergTransformH Φ r := by
  rw [radial_height_multiplier_at_I Φ _ hi hA]
  simp only [selbergTransformH, add_sub_cancel_left]

end SelbergZeta
