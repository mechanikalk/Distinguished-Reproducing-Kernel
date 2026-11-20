import HilbertPolya.DeformedProjectorHardy

/-!
Exact low-degree Newton coefficients of the stiffness-deformed recurrence.
The native profile is recovered at every degree. For a general stiffness,
even the second and third coefficients involve differences of adjacent
stiffnesses; a native-style nested product is not automatic.
-/

noncomputable section
namespace HilbertPolya.DeformedNewtonCoefficients

open Finset
open HilbertPolya.DeformedProjectorHardy
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.DualFaceBinomialBridge
open HilbertPolya.DualFaceBinomialInversion

/-- The inverse binomial transform remains a finite exact identity for every
stiffness, including profiles outside the Hardy growth cone. -/
theorem deformedNewtonCoeff_eq_inverse_sum (s : ℕ → ℝ) (μ : ℂ) (k : ℕ) :
    deformedNewtonCoeff s μ k = ∑ d ∈ range (k + 1),
      (-1 : ℂ) ^ (k - d) * (k.choose d : ℂ) * deformedResponse s μ d := by
  simpa only [deformedNewtonCoeff, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, nsmul_eq_mul, mul_one,
    zero_add] using fwdDiff_iter_eq_sum_shift (1 : ℕ) (deformedResponse s μ) k 0

@[simp] theorem deformedNewtonCoeff_zero (s : ℕ → ℝ) (μ : ℂ) :
    deformedNewtonCoeff s μ 0 = 1 := rfl

theorem deformedNewtonCoeff_one (s : ℕ → ℝ) (μ : ℂ) (h0 : s 0 ≠ 0) :
    deformedNewtonCoeff s μ 1 = μ / (2 * (s 0 : ℂ)) := by
  rw [deformedNewtonCoeff_eq_inverse_sum]
  simp [sum_range_succ, deformedResponse_one]
  have h0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  field_simp
  ring

/-- The second response polynomial, with its exact local stiffness factors. -/
theorem deformedResponse_two (s : ℕ → ℝ) (μ : ℂ)
    (h0 : s 0 ≠ 0) (h1 : s 1 ≠ 0) :
    deformedResponse s μ 2 =
      (μ ^ 2 + 3 * ((s 0 : ℂ) + (s 1 : ℂ)) * μ +
        6 * (s 0 : ℂ) * (s 1 : ℂ)) / (6 * (s 0 : ℂ) * (s 1 : ℂ)) := by
  rw [deformedResponse_succ_succ s μ 0, deformedResponse_zero,
    deformedResponse_one]
  have h0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have h1c : (s 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
  norm_num
  field_simp
  ring

/-- In particular, the second Newton root depends on `s 1 - s 0`. -/
theorem deformedNewtonCoeff_two (s : ℕ → ℝ) (μ : ℂ)
    (h0 : s 0 ≠ 0) (h1 : s 1 ≠ 0) :
    deformedNewtonCoeff s μ 2 =
      μ * (μ + 3 * (s 0 : ℂ) - 3 * (s 1 : ℂ)) /
        (6 * (s 0 : ℂ) * (s 1 : ℂ)) := by
  rw [deformedNewtonCoeff_eq_inverse_sum]
  simp only [sum_range_succ]
  norm_num [deformedResponse_zero, deformedResponse_one,
    deformedResponse_two s μ h0 h1]
  have h0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have h1c : (s 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
  field_simp
  ring

theorem deformedResponse_three (s : ℕ → ℝ) (μ : ℂ)
    (h0 : s 0 ≠ 0) (h1 : s 1 ≠ 0) (h2 : s 2 ≠ 0) :
    deformedResponse s μ 3 =
      (μ ^ 3 + (3 * (s 0 : ℂ) + 5 * (s 1 : ℂ) + 4 * (s 2 : ℂ)) * μ ^ 2 +
        12 * ((s 0 : ℂ) * (s 1 : ℂ) + (s 0 : ℂ) * (s 2 : ℂ) +
          (s 1 : ℂ) * (s 2 : ℂ)) * μ +
        24 * (s 0 : ℂ) * (s 1 : ℂ) * (s 2 : ℂ)) /
        (24 * (s 0 : ℂ) * (s 1 : ℂ) * (s 2 : ℂ)) := by
  rw [deformedResponse_succ_succ s μ 1,
    deformedResponse_two s μ h0 h1, deformedResponse_one]
  have h0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have h1c : (s 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
  have h2c : (s 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2
  norm_num
  field_simp
  ring

theorem deformedNewtonCoeff_three (s : ℕ → ℝ) (μ : ℂ)
    (h0 : s 0 ≠ 0) (h1 : s 1 ≠ 0) (h2 : s 2 ≠ 0) :
    deformedNewtonCoeff s μ 3 =
      μ * (μ ^ 2 + (3 * (s 0 : ℂ) + 5 * (s 1 : ℂ) - 8 * (s 2 : ℂ)) * μ +
        12 * ((s 0 : ℂ) * (s 1 : ℂ) - 2 * (s 0 : ℂ) * (s 2 : ℂ) +
          (s 1 : ℂ) * (s 2 : ℂ))) /
        (24 * (s 0 : ℂ) * (s 1 : ℂ) * (s 2 : ℂ)) := by
  rw [deformedNewtonCoeff_eq_inverse_sum]
  simp only [sum_range_succ]
  norm_num [deformedResponse_zero, deformedResponse_one,
    deformedResponse_two s μ h0 h1, deformedResponse_three s μ h0 h1 h2]
  have h0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have h1c : (s 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
  have h2c : (s 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2
  field_simp
  ring

/-- The nonzero root of the second Newton coefficient tests whether the third
coefficient continues the same nested-product pattern. -/
theorem third_coefficient_at_second_root (s : ℕ → ℝ)
    (h0 : s 0 ≠ 0) (h1 : s 1 ≠ 0) (h2 : s 2 ≠ 0) :
    deformedNewtonCoeff s (3 * ((s 1 : ℂ) - (s 0 : ℂ))) 3 =
      3 * ((s 1 : ℂ) - (s 0 : ℂ)) *
        (2 * (s 1 : ℂ) - (s 0 : ℂ) - (s 2 : ℂ)) /
          (2 * (s 0 : ℂ) * (s 2 : ℂ)) := by
  rw [deformedNewtonCoeff_three s _ h0 h1 h2]
  have h0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have h1c : (s 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
  have h2c : (s 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2
  field_simp
  ring

/-- With nonzero stiffness and a nonzero first stiffness increment, sharing
the second Newton root requires an affine first three stiffness values. -/
theorem third_shares_second_root_iff (s : ℕ → ℝ)
    (h0 : s 0 ≠ 0) (h1 : s 1 ≠ 0) (h2 : s 2 ≠ 0) (h10 : s 1 ≠ s 0) :
    deformedNewtonCoeff s (3 * ((s 1 : ℂ) - (s 0 : ℂ))) 3 = 0 ↔
      s 2 = 2 * s 1 - s 0 := by
  rw [third_coefficient_at_second_root s h0 h1 h2]
  have h0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have h2c : (s 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2
  have h10c : (s 1 : ℂ) - (s 0 : ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast h10)
  rw [div_eq_zero_iff]
  simp only [mul_eq_zero, h0c, h2c, h10c, or_false]
  norm_num
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  · intro h
    rw [h]
    push_cast
    ring

end HilbertPolya.DeformedNewtonCoefficients
