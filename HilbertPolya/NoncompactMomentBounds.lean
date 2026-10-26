import HilbertPolya.NoncompactRadialIdentification
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The rank-weighted finite moment satisfies a sharp Cauchy–Schwarz bound for
every complex coefficient sequence. The total rank weight is precisely the
degree-N coherent-projector coefficient. No endpoint, recurrence, or reality
hypothesis is needed for this bound.
-/

noncomputable section
namespace HilbertPolya.NoncompactMomentBounds

open Finset
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactRadialIdentification

/-- The sum of section-space ranks through degree `N`. -/
theorem rank_weight_sum (N : ℕ) :
    (∑ d ∈ range (N + 1), ((d : ℝ) + 1)) =
      ((N : ℝ) + 1) * ((N : ℝ) + 2) / 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring

/-- The accumulated rank is the real coherent-projector weight. -/
theorem rank_weight_sum_eq_projectorWeight (N : ℕ) :
    (∑ d ∈ range (N + 1), ((d : ℝ) + 1)) = (projectorWeight N).re := by
  rw [rank_weight_sum]
  simp [projectorWeight, Complex.mul_re]

private theorem weighted_real_sq_le (N : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ range (N + 1), ((d : ℝ) + 1) * f d) ^ 2 ≤
      (∑ d ∈ range (N + 1), ((d : ℝ) + 1)) *
        ∑ d ∈ range (N + 1), ((d : ℝ) + 1) * (f d) ^ 2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul (range (N + 1))
  · intro d _
    positivity
  · intro d _
    positivity
  · intro d _
    ring

/-- Sharp weighted Cauchy–Schwarz for the full complex moment, with no root
or reality assumption. -/
theorem projectorMomentSum_normSq_le (N : ℕ) (v : ℕ → ℂ) :
    Complex.normSq (projectorMomentSum N v) ≤
      (((N : ℝ) + 1) * ((N : ℝ) + 2) / 2) * rankNorm N v := by
  have hre := weighted_real_sq_le N (fun d => (v d).re)
  have him := weighted_real_sq_le N (fun d => (v d).im)
  have hsum := add_le_add hre him
  rw [← mul_add, ← sum_add_distrib, rank_weight_sum] at hsum
  simpa [projectorMomentSum, rankNorm, Complex.normSq_apply, Complex.re_sum,
    Complex.im_sum, Complex.mul_re, Complex.mul_im, mul_add, pow_two] using hsum

/-- The moment bound written directly using the existing projector weight. -/
theorem projectorMomentSum_normSq_le_projectorWeight (N : ℕ) (v : ℕ → ℂ) :
    Complex.normSq (projectorMomentSum N v) ≤
      (projectorWeight N).re * rankNorm N v := by
  rw [← rank_weight_sum_eq_projectorWeight, rank_weight_sum]
  exact projectorMomentSum_normSq_le N v

/-- In particular, the real part of any moment satisfies the same bound. -/
theorem projectorMomentSum_re_sq_le (N : ℕ) (v : ℕ → ℂ) :
    (projectorMomentSum N v).re ^ 2 ≤
      (projectorWeight N).re * rankNorm N v := by
  have h := projectorMomentSum_normSq_le_projectorWeight N v
  rw [Complex.normSq_apply] at h
  nlinarith [sq_nonneg (projectorMomentSum N v).im]

/-- Constant sequences attain the bound, so the coefficient cannot be
decreased uniformly over all sequences. -/
theorem projectorMomentSum_constant_normSq (N : ℕ) (z : ℂ) :
    Complex.normSq (projectorMomentSum N (fun _ => z)) =
      (projectorWeight N).re * rankNorm N (fun _ => z) := by
  have hm : projectorMomentSum N (fun _ => z) =
      ((∑ d ∈ range (N + 1), ((d : ℝ) + 1) : ℝ) : ℂ) * z := by
    simp [projectorMomentSum, sum_mul]
  rw [hm, Complex.normSq_mul]
  unfold rankNorm
  rw [← sum_mul, rank_weight_sum_eq_projectorWeight]
  rw [Complex.normSq_ofReal]
  ring

end HilbertPolya.NoncompactMomentBounds
