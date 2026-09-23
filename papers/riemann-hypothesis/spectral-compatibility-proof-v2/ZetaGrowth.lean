import FractionalPartMellin

/-! Polynomial growth of the zeta function in the right half-plane, from the
fractional-part tail identity. This is the input the Borel–Carathéodory
argument needs: `log|ζ|` is bounded by a multiple of `log|s|`. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Set

/-- The tail integral is bounded by `1/Re s`. -/
theorem norm_fractTailIntegral_le {s : ℂ} (hs : 0 < s.re) :
    ‖fractTailIntegral s‖ ≤ 1 / s.re := by
  rw [fractTailIntegral_eq]
  have hint : (∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1)) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith) one_pos]
    rw [show (-s.re - 1 + 1 : ℝ) = -s.re by ring, Real.one_rpow, neg_div, div_neg, neg_neg]
  calc ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) := by
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) ?_
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun t ht => ?_
        have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre : (-s - 1).re = -s.re - 1 := by simp
        rw [hre]
        calc Int.fract t * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) := by
              gcongr
              exact (Int.fract_lt_one t).le
          _ = t ^ (-s.re - 1) := one_mul _
    _ = 1 / s.re := hint

/-- Polynomial growth: `|ζ(s)| ≤ |s| (1/|s-1| + 1/Re s)` on the right half-plane. -/
theorem norm_riemannZeta_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 / ‖s - 1‖ + 1 / s.re) := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hI := fractTailIntegral_eq_of_re_pos hs hs1
  -- ζ(s) = s (1/(s-1) - I(s))
  have hζ : riemannZeta s = s * (1 / (s - 1) - fractTailIntegral s) := by
    rw [hI]
    field_simp
    ring
  rw [hζ, norm_mul]
  gcongr
  calc ‖1 / (s - 1) - fractTailIntegral s‖ ≤ ‖1 / (s - 1)‖ + ‖fractTailIntegral s‖ :=
        norm_sub_le _ _
    _ ≤ 1 / ‖s - 1‖ + 1 / s.re := by
        rw [norm_div, norm_one]
        exact add_le_add le_rfl (norm_fractTailIntegral_le hs)

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.norm_fractTailIntegral_le
#print axioms CompactDualSpectrum.norm_riemannZeta_le
