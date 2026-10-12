import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic

/-!
Exact archimedean comparisons for the degree-three Mellin phase.

The conductor-four factor and the even/odd real gamma factors multiply to
the complex-place gamma factor. These are identities of scalar functions;
they do not construct a Dedekind zeta function, an arithmetic group action,
or a reducing projection on the geometric section space.

The geometric convention is `Gamma (p / 2 - I * t / 2) /
Gamma (p / 2 + I * t / 2)`. Thus `gammaPhase (3 / 2) t` is the actual
degree-three phase, and `gammaPhase (1 / 4) t` is the quarter-gamma factor.
-/

noncomputable section
namespace Drk.FPL.ArithmeticGammaFactorization

open Complex

/-- A gamma ratio at a positive real shift, with the boost frequency fixed. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.gammaPhase
def gammaPhase (a t : ℝ) : ℂ :=
  Gamma ((a : ℂ) - I * t / 2) / Gamma ((a : ℂ) + I * t / 2)

/-- The numerator/denominator ratio of a completion factor across `s ↦ 1 - s`. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.reflectionRatio
def reflectionRatio (A : ℂ → ℂ) (s : ℂ) : ℂ := A (1 - s) / A s

/-- The conductor-four odd character's archimedean factor. This normalization
is one half of the often used `(4 / π)^((s + 1) / 2) * Gamma ((s + 1) / 2)`. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.oddConductorFourFactor
def oddConductorFourFactor (s : ℂ) : ℂ :=
  (4 : ℂ) ^ (s / 2) * Gammaℝ (s + 1)

/-- The discriminant-four complex-place factor, in Deligne's convention. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.gaussianFactor
def gaussianFactor (s : ℂ) : ℂ :=
  (4 : ℂ) ^ (s / 2) * Gammaℂ s

/-- The exact archimedean factorization, including the conductor-four term.
No arithmetic zeta or Hilbert-space decomposition is asserted. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.archimedean_factorization
theorem archimedean_factorization (s : ℂ) :
    Gammaℝ s * oddConductorFourFactor s = gaussianFactor s := by
  unfold oddConductorFourFactor gaussianFactor
  rw [← mul_assoc, mul_comm (Gammaℝ s), mul_assoc,
    Gammaℝ_mul_Gammaℝ_add_one]

/-- Scalar reflection ratios multiply whenever their completion factors do.
The identity also respects Lean's totalized division at zeros. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.reflectionRatio_mul
theorem reflectionRatio_mul (A B : ℂ → ℂ) (s : ℂ) :
    reflectionRatio (fun z => A z * B z) s =
      reflectionRatio A s * reflectionRatio B s := by
  simp only [reflectionRatio]
  exact (div_mul_div_comm (A (1 - s)) (A s) (B (1 - s)) (B s)).symm

/-- The Gaussian reflection ratio is the product of the even and odd ratios;
this is a product identity, not extraction of a factor by projection. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.reflection_factorization
theorem reflection_factorization (s : ℂ) :
    reflectionRatio gaussianFactor s =
      reflectionRatio Gammaℝ s * reflectionRatio oddConductorFourFactor s := by
  rw [← reflectionRatio_mul]
  congr 1
  funext z
  exact (archimedean_factorization z).symm

/-- The critical-line parameter uses the arithmetic frequency without a
silent rescaling of the geometric boost generator. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.criticalLine
def criticalLine (t : ℝ) : ℂ := 1 / 2 + I * t

-- Review role: SUPPORT | ArithmeticGammaFactorization.criticalLine_neg
theorem criticalLine_neg (t : ℝ) : criticalLine (-t) = 1 - criticalLine t := by
  simp only [criticalLine, Complex.ofReal_neg]
  ring

/-- A nonvanishing completion factor gives a two-step reflection ratio. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.reflectionRatio_reversal
theorem reflectionRatio_reversal (A : ℂ → ℂ) (s : ℂ)
    (hs : A s ≠ 0) (hr : A (1 - s) ≠ 0) :
    reflectionRatio A s * reflectionRatio A (1 - s) = 1 := by
  have he : 1 - (1 - s) = s := by ring
  simp only [reflectionRatio, he]
  rw [div_mul_div_comm, mul_comm (A s)]
  exact div_self (mul_ne_zero hr hs)

/-- Positive real part excludes poles and totalized gamma zeros on this line. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.gammaR_critical_ne_zero
theorem gammaR_critical_ne_zero (t : ℝ) : Gammaℝ (criticalLine t) ≠ 0 := by
  apply Gammaℝ_ne_zero_of_re_pos
  norm_num [criticalLine]

/-- The conductor-four odd factor is nonzero throughout the critical line. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.odd_critical_ne_zero
theorem odd_critical_ne_zero (t : ℝ) : oddConductorFourFactor (criticalLine t) ≠ 0 := by
  apply mul_ne_zero
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl (by norm_num))
  · apply Gammaℝ_ne_zero_of_re_pos
    norm_num [criticalLine]

/-- The complex-place factor inherits nonvanishing from the exact product. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.gaussian_critical_ne_zero
theorem gaussian_critical_ne_zero (t : ℝ) : gaussianFactor (criticalLine t) ≠ 0 := by
  rw [← archimedean_factorization]
  exact mul_ne_zero (gammaR_critical_ne_zero t) (odd_critical_ne_zero t)

/-- Reversal in the arithmetic frequency, ready for a function-space
reflection construction once that factor's nonvanishing is supplied. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.critical_reflectionRatio_reversal
theorem critical_reflectionRatio_reversal (A : ℂ → ℂ) (t : ℝ)
    (hA : ∀ r : ℝ, A (criticalLine r) ≠ 0) :
    reflectionRatio A (criticalLine t) * reflectionRatio A (criticalLine (-t)) = 1 := by
  rw [criticalLine_neg]
  apply reflectionRatio_reversal A (criticalLine t) (hA t)
  rw [← criticalLine_neg]
  exact hA (-t)

/-- The gamma ratio at a positive shift has nonzero numerator and denominator. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.gammaPhase_ne_zero
theorem gammaPhase_ne_zero (a t : ℝ) (ha : 0 < a) : gammaPhase a t ≠ 0 := by
  apply div_ne_zero <;> apply Gamma_ne_zero_of_re_pos <;> simpa using ha

/-- Reversing the boost frequency inverts its gamma ratio exactly. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.gammaPhase_reversal
theorem gammaPhase_reversal (a t : ℝ) (ha : 0 < a) :
    gammaPhase a t * gammaPhase a (-t) = 1 := by
  have hm : Gamma ((a : ℂ) - I * t / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hp : Gamma ((a : ℂ) + I * t / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simpa using ha)
  simp only [gammaPhase, Complex.ofReal_neg, mul_neg, neg_div, sub_neg_eq_add,
    ← sub_eq_add_neg]
  rw [div_mul_div_comm, mul_comm (Gamma ((a : ℂ) + I * t / 2))]
  exact div_self (mul_ne_zero hm hp)

/-- Gamma recurrence retains a nonconstant rational correction. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.gammaPhase_recurrence
theorem gammaPhase_recurrence (a t : ℝ) (ha : 0 < a) :
    gammaPhase (a + 1) t =
      (((a : ℂ) - I * t / 2) / ((a : ℂ) + I * t / 2)) * gammaPhase a t := by
  have hm : (a : ℂ) - I * t / 2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  have hp : (a : ℂ) + I * t / 2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  unfold gammaPhase
  have em : ((a + 1 : ℝ) : ℂ) - I * t / 2 = ((a : ℂ) - I * t / 2) + 1 := by
    push_cast
    ring
  have ep : ((a + 1 : ℝ) : ℂ) + I * t / 2 = ((a : ℂ) + I * t / 2) + 1 := by
    push_cast
    ring
  rw [em, ep, Gamma_add_one _ hm, Gamma_add_one _ hp]
  exact (div_mul_div_comm ((a : ℂ) - I * t / 2) ((a : ℂ) + I * t / 2)
    (Gamma ((a : ℂ) - I * t / 2)) (Gamma ((a : ℂ) + I * t / 2))).symm

/-- Duplication first gives a product of two gamma ratios, with the power of
two retained. This identity is valid even at totalized gamma zeros. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.gamma_ratio_duplication_product
theorem gamma_ratio_duplication_product (z w : ℂ) :
    (Gamma z / Gamma w) * (Gamma (z + 1 / 2) / Gamma (w + 1 / 2)) =
      (Gamma (2 * z) / Gamma (2 * w)) * (2 : ℂ) ^ (2 * w - 2 * z) := by
  have hs : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 Real.pi_pos))
  rw [div_mul_div_comm, Gamma_mul_Gamma_add_half z, Gamma_mul_Gamma_add_half w,
    mul_div_mul_right _ _ hs, ← div_mul_div_comm,
    ← Complex.cpow_sub _ _ (by norm_num : (2 : ℂ) ≠ 0)]
  congr 2
  ring

/-- Solving duplication for the original gamma ratio does not select one of
its two factors. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.gamma_ratio_duplication
theorem gamma_ratio_duplication (z w : ℂ) :
    Gamma (2 * z) / Gamma (2 * w) =
      (2 : ℂ) ^ (2 * z - 2 * w) *
        ((Gamma z / Gamma w) * (Gamma (z + 1 / 2) / Gamma (w + 1 / 2))) := by
  rw [gamma_ratio_duplication_product, mul_left_comm,
    ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
  have he : 2 * z - 2 * w + (2 * w - 2 * z) = 0 := by ring
  rw [he, Complex.cpow_zero, mul_one]

/-- Direct duplication halves the frequency and gives shifts `a / 2` and
`a / 2 + 1 / 2`; it does not leave the original spectral parameter fixed. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.gammaPhase_duplication
theorem gammaPhase_duplication (a t : ℝ) :
    gammaPhase a t = (2 : ℂ) ^ (-I * t) *
      (gammaPhase (a / 2) (t / 2) * gammaPhase (a / 2 + 1 / 2) (t / 2)) := by
  have h := gamma_ratio_duplication
    ((a : ℂ) / 2 - I * t / 4) ((a : ℂ) / 2 + I * t / 4)
  simp only [gammaPhase, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  convert h using 1 <;> congr 2 <;> ring_nf

/-- At the fixed geometric frequency the two shifts are `3 / 4` and `5 / 4`. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.degree_three_duplication
theorem degree_three_duplication (t : ℝ) :
    gammaPhase (3 / 2) t = (2 : ℂ) ^ (-I * t) *
      (gammaPhase (3 / 4) (t / 2) * gammaPhase (5 / 4) (t / 2)) := by
  convert gammaPhase_duplication (3 / 2) t using 1
  norm_num

/-- Obtaining the quarter and three-quarter factors from degree three requires
both doubling the input frequency and retaining the recurrence correction. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.degree_three_rescaled
theorem degree_three_rescaled (t : ℝ) :
    gammaPhase (3 / 2) (2 * t) =
      (((1 / 2 : ℂ) - I * t) / ((1 / 2 : ℂ) + I * t)) *
        (2 : ℂ) ^ (-2 * I * t) * (gammaPhase (1 / 4) t * gammaPhase (3 / 4) t) := by
  have hr := gammaPhase_recurrence (1 / 2) (2 * t) (by norm_num)
  have hd := gammaPhase_duplication (1 / 2) (2 * t)
  norm_num at hr hd
  rw [hr, hd]
  have hm : (1 / 2 : ℂ) - I * (2 * t) / 2 = 1 / 2 - I * t := by ring
  have hp : (1 / 2 : ℂ) + I * (2 * t) / 2 = 1 / 2 + I * t := by ring
  have he : -(I * (2 * (t : ℂ))) = -2 * I * t := by ring
  rw [hm, hp, he]
  ring

/-- The real-place gamma ratio displays its power of pi explicitly. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.gammaR_ratio
theorem gammaR_ratio (z w : ℂ) :
    Gammaℝ z / Gammaℝ w =
      (Real.pi : ℂ) ^ ((w - z) / 2) * (Gamma (z / 2) / Gamma (w / 2)) := by
  rw [Gammaℝ_def, Gammaℝ_def, ← div_mul_div_comm,
    ← Complex.cpow_sub _ _ (by exact_mod_cast Real.pi_ne_zero)]
  congr 2
  ring

/-- The Riemann completion's gamma ratio on `s = 1 / 2 + I * t`. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.riemann_reflection_formula
theorem riemann_reflection_formula (t : ℝ) :
    reflectionRatio Gammaℝ (criticalLine t) =
      (Real.pi : ℂ) ^ (I * t) * gammaPhase (1 / 4) t := by
  rw [reflectionRatio, gammaR_ratio]
  simp only [criticalLine, gammaPhase, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  congr 2 <;> ring_nf

/-- The odd character includes the conductor-four phase. Keeping its two
powers separate avoids hiding the conductor in a choice of time origin. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.odd_reflection_formula
theorem odd_reflection_formula (t : ℝ) :
    reflectionRatio oddConductorFourFactor (criticalLine t) =
      (4 : ℂ) ^ (-I * t) *
        ((Real.pi : ℂ) ^ (I * t) * gammaPhase (3 / 4) t) := by
  unfold reflectionRatio oddConductorFourFactor
  rw [← div_mul_div_comm,
    ← Complex.cpow_sub _ _ (by norm_num : (4 : ℂ) ≠ 0), gammaR_ratio]
  simp only [criticalLine, gammaPhase, Complex.ofReal_div, Complex.ofReal_ofNat]
  congr 2 <;> ring_nf

/-- The explicit even/odd product at the same arithmetic frequency. This
theorem supplies no invariant projection or identification of a zeta spectrum. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.gaussian_reflection_formula
theorem gaussian_reflection_formula (t : ℝ) :
    reflectionRatio gaussianFactor (criticalLine t) =
      ((Real.pi : ℂ) ^ (I * t) * gammaPhase (1 / 4) t) *
        ((4 : ℂ) ^ (-I * t) *
          ((Real.pi : ℂ) ^ (I * t) * gammaPhase (3 / 4) t)) := by
  rw [reflection_factorization, riemann_reflection_formula, odd_reflection_formula]

private theorem four_cpow (z : ℂ) : (4 : ℂ) ^ z = (2 : ℂ) ^ (2 * z) := by
  calc
    (4 : ℂ) ^ z = (2 : ℂ) ^ z * (2 : ℂ) ^ z := by
      convert Complex.mul_cpow_ofReal_nonneg
        (a := 2) (b := 2) (by norm_num) (by norm_num) z using 1
      norm_num
    _ = (2 : ℂ) ^ (2 * z) := by
      rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      congr 1
      ring

/-- Collecting the elementary powers leaves the two gamma ratios visible. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.gaussian_reflection_gamma_product
theorem gaussian_reflection_gamma_product (t : ℝ) :
    reflectionRatio gaussianFactor (criticalLine t) =
      (Real.pi : ℂ) ^ (2 * I * t) * (2 : ℂ) ^ (-2 * I * t) *
        (gammaPhase (1 / 4) t * gammaPhase (3 / 4) t) := by
  rw [gaussian_reflection_formula, four_cpow]
  have hp : (Real.pi : ℂ) ^ (I * t) * (Real.pi : ℂ) ^ (I * t) =
      (Real.pi : ℂ) ^ (2 * I * t) := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast Real.pi_ne_zero)]
    congr 1
    ring
  have he : (2 : ℂ) * (-I * t) = -2 * I * t := by ring
  rw [he]
  calc
    _ = ((Real.pi : ℂ) ^ (I * t) * (Real.pi : ℂ) ^ (I * t)) *
        (2 : ℂ) ^ (-2 * I * t) * (gammaPhase (1 / 4) t * gammaPhase (3 / 4) t) := by ring
    _ = _ := by rw [hp]

/-- The correction required when comparing the degree-three phase at twice
the frequency with the conductor-normalized complex-place phase. -/
-- Review role: SUPPORT | ArithmeticGammaFactorization.degreeThreeCorrection
def degreeThreeCorrection (t : ℝ) : ℂ :=
  (((1 / 2 : ℂ) - I * t) / ((1 / 2 : ℂ) + I * t)) *
    (Real.pi : ℂ) ^ (-2 * I * t)

/-- The exact geometric/arithmetic gamma comparison, with the frequency
rescaling and the nonconstant recurrence correction both explicit. -/
-- Review role: BRIDGE | ArithmeticGammaFactorization.degree_three_eq_corrected_gaussian
theorem degree_three_eq_corrected_gaussian (t : ℝ) :
    gammaPhase (3 / 2) (2 * t) =
      degreeThreeCorrection t * reflectionRatio gaussianFactor (criticalLine t) := by
  rw [degree_three_rescaled, gaussian_reflection_gamma_product]
  unfold degreeThreeCorrection
  have hp : (Real.pi : ℂ) ^ (-2 * I * t) * (Real.pi : ℂ) ^ (2 * I * t) = 1 := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast Real.pi_ne_zero)]
    have he : -2 * I * (t : ℂ) + 2 * I * t = 0 := by ring
    rw [he, Complex.cpow_zero]
  calc
    _ = (((1 / 2 : ℂ) - I * t) / ((1 / 2 : ℂ) + I * t)) *
        ((Real.pi : ℂ) ^ (-2 * I * t) * (Real.pi : ℂ) ^ (2 * I * t)) *
        (2 : ℂ) ^ (-2 * I * t) * (gammaPhase (1 / 4) t * gammaPhase (3 / 4) t) := by
      rw [hp, mul_one]
    _ = _ := by ring

end Drk.FPL.ArithmeticGammaFactorization
