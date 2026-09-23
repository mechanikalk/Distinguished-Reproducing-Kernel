import PerronMoebius
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Convergence threshold for the shifted Perron integral with higher-order
smoothing.

Smoothing weights `(1 - log n/log N)^k` correspond to the kernel
`N^w / w^{k+1}`. On a shifted line `Re w = δ` where `1/ζ(s+w)` is only known
to grow polynomially with exponent `A`, the integrand is integrable exactly
when `A < k` (`integrable_polynomial_div_perronLine_pow`,
`integrable_shifted_perron_of_polynomial_bound`). So a polynomial bound such
as `inv_riemannZeta_polynomial_bound` suffices for the contour shift once
`k > A`. It does not suffice for the `L²` estimate on the critical line, which
needs `A < 1/2`; see the discussion in the README. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Set Filter Topology

theorem norm_perronLine_ge {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Real.sqrt (min (δ ^ 2) 1 / 2) * (1 + |t|) ≤ ‖perronLine δ t‖ := by
  have hm : 0 ≤ min (δ ^ 2) 1 / 2 := by positivity
  have h1 : min (δ ^ 2) 1 ≤ δ ^ 2 := min_le_left _ _
  have h2 : min (δ ^ 2) 1 ≤ 1 := min_le_right _ _
  have hpi := Real.two_le_pi
  have hsq : (Real.sqrt (min (δ ^ 2) 1 / 2) * (1 + |t|)) ^ 2 ≤ ‖perronLine δ t‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm, norm_perronLine_sq]
    have habs : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [abs_nonneg t, sq_nonneg (|t| - 1), mul_le_mul_of_nonneg_right h2 (sq_nonneg t),
      mul_nonneg (sq_nonneg t) (by nlinarith [hpi] : (0 : ℝ) ≤ 4 * Real.pi ^ 2 - 1)]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

/-- Integrability threshold: `(|t| + C)^A / ‖δ + 2πit‖^{k+1}` is integrable when `A < k`. -/
theorem integrable_polynomial_div_perronLine_pow {δ A C : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A)
    (hC : 1 ≤ C) {k : ℕ} (hk : A < k) :
    Integrable (fun t : ℝ => (|t| + C) ^ A / ‖perronLine δ t‖ ^ (k + 1)) := by
  set m : ℝ := Real.sqrt (min (δ ^ 2) 1 / 2) with hm
  have hmpos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have hr : (Module.finrank ℝ ℝ : ℝ) < (k + 1 : ℝ) - A := by
    rw [Module.finrank_self]
    push_cast
    linarith
  refine (integrable_one_add_norm (μ := (volume : Measure ℝ)) hr).const_mul
    (C ^ A / m ^ (k + 1)) |>.mono' ?_ (Eventually.of_forall fun t => ?_)
  · refine (Continuous.div ?_ ((perronLine_continuous δ).norm.pow (k + 1))
      fun t => pow_ne_zero _ (norm_ne_zero_iff.mpr (perronLine_ne_zero hδ t))).aestronglyMeasurable
    exact (continuous_abs.add continuous_const).rpow_const fun t => Or.inr hA
  · have ht1 : 0 < 1 + |t| := by positivity
    have hz := norm_perronLine_ge hδ t
    have hzpos : 0 < ‖perronLine δ t‖ := norm_pos_iff.mpr (perronLine_ne_zero hδ t)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have hnum : (|t| + C) ^ A ≤ C ^ A * (1 + |t|) ^ A := by
      rw [← Real.mul_rpow (by linarith) ht1.le]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg t]) hA
    have hden : (m * (1 + |t|)) ^ (k + 1) ≤ ‖perronLine δ t‖ ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) hz _
    calc (|t| + C) ^ A / ‖perronLine δ t‖ ^ (k + 1)
        ≤ (C ^ A * (1 + |t|) ^ A) / (m * (1 + |t|)) ^ (k + 1) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = C ^ A / m ^ (k + 1) * (1 + |t|) ^ (-((k + 1 : ℝ) - A)) := by
          have hpow : (1 + |t|) ^ ((k : ℝ) + 1) = (1 + |t|) ^ (k + 1) := by
            rw [← Real.rpow_natCast]
            norm_cast
          rw [mul_pow, Real.rpow_neg ht1.le, Real.rpow_sub ht1, hpow]
          field_simp

/-- The shifted Perron integrand of smoothing order `k` is integrable on
`Re w = δ` whenever `1/ζ(s + w)` obeys a polynomial bound of exponent `A < k`. -/
theorem integrable_shifted_perron_of_polynomial_bound {δ A C : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A)
    (hC : 1 ≤ C) {k : ℕ} (hk : A < k) (s : ℂ) (N : ℕ)
    (hcont : Continuous fun t : ℝ => (riemannZeta (s + perronLine δ t))⁻¹)
    (hζ : ∀ t : ℝ, ‖(riemannZeta (s + perronLine δ t))⁻¹‖ ≤ (|t| + C) ^ A) :
    Integrable (fun t : ℝ => (riemannZeta (s + perronLine δ t))⁻¹ *
      ((N : ℂ) ^ (perronLine δ t) / (perronLine δ t) ^ (k + 1))) := by
  refine ((integrable_polynomial_div_perronLine_pow hδ hA hC hk).const_mul ((N : ℝ) ^ δ)).mono'
    ?_ (Eventually.of_forall fun t => ?_)
  · refine (hcont.mul (Continuous.div ?_ ((perronLine_continuous δ).pow (k + 1))
      fun t => pow_ne_zero _ (perronLine_ne_zero hδ t))).aestronglyMeasurable
    exact (perronLine_continuous δ).const_cpow (Or.inr (perronLine_ne_zero hδ))
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, Complex.zero_cpow (perronLine_ne_zero hδ t), zero_div, mul_zero,
        norm_zero]
      positivity
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [norm_mul, norm_div, norm_pow, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hN', perronLine_re]
    calc ‖(riemannZeta (s + perronLine δ t))⁻¹‖ * ((N : ℝ) ^ δ / ‖perronLine δ t‖ ^ (k + 1))
        ≤ (|t| + C) ^ A * ((N : ℝ) ^ δ / ‖perronLine δ t‖ ^ (k + 1)) := by
          gcongr
          exact hζ t
      _ = (N : ℝ) ^ δ * ((|t| + C) ^ A / ‖perronLine δ t‖ ^ (k + 1)) := by ring

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.integrable_polynomial_div_perronLine_pow
#print axioms CompactDualSpectrum.integrable_shifted_perron_of_polynomial_bound
