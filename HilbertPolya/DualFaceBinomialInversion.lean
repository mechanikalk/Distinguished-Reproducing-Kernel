import HilbertPolya.DualFaceBinomialBridge
import Mathlib.Algebra.Group.ForwardDiff

/-!
Exact inverse of the finite binomial correspondence between the radial
coefficients and the noncompact projector response. The inverse is the
forward difference at zero, by the Gregory--Newton formula. No convergence
or arithmetic spectral identification is used.
-/

noncomputable section
namespace HilbertPolya.DualFaceBinomialInversion

open Finset
open HilbertPolya.DualFaceBinomialBridge
open HilbertPolya.NoncompactBoundaryZeros

/-- The triangular binomial transform loses no sequence coefficients. -/
theorem binomialTransform_injective : Function.Injective binomialTransform := by
  intro b c h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := congrFun h n
    simp only [binomialTransform, sum_range_succ, Nat.choose_self,
      Nat.cast_one, one_mul] at hn
    have hsum : (∑ k ∈ range n, (n.choose k : ℂ) * b k) =
        ∑ k ∈ range n, (n.choose k : ℂ) * c k := by
      apply sum_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk)]
    rw [hsum] at hn
    exact add_left_cancel hn

/-- Every sequence is recovered from its successive forward differences at
zero by the finite Gregory--Newton formula. -/
theorem binomialTransform_forwardDifferences (v : ℕ → ℂ) :
    binomialTransform (fun k => (fwdDiff (1 : ℕ))^[k] v 0) = v := by
  funext n
  simpa only [binomialTransform, nsmul_eq_mul, mul_one, zero_add] using
    (shift_eq_sum_fwdDiff_iter (1 : ℕ) v n 0).symm

/-- The forward differences invert the binomial transform exactly. -/
theorem forwardDifferences_binomialTransform (b : ℕ → ℂ) (k : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (binomialTransform b) 0 = b k := by
  exact congrFun (binomialTransform_injective
    (binomialTransform_forwardDifferences (binomialTransform b))) k

/-- Explicit alternating-sum inverse of the generic binomial transform. -/
theorem inverse_binomialTransform (b : ℕ → ℂ) (k : ℕ) :
    b k = ∑ d ∈ range (k + 1),
      (-1 : ℂ) ^ (k - d) * (k.choose d : ℂ) * binomialTransform b d := by
  rw [← forwardDifferences_binomialTransform b k]
  simpa only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, nsmul_eq_mul, mul_one, zero_add] using
    fwdDiff_iter_eq_sum_shift (1 : ℕ) (binomialTransform b) k 0

/-- The scaled radial coefficient is the corresponding forward difference
of the canonical noncompact projector response at zero. -/
theorem scaledRadialCoeff_eq_forwardDifference (μ : ℂ) (k : ℕ) :
    scaledRadialCoeff μ k =
      (fwdDiff (1 : ℕ))^[k] (projectorResponse μ) 0 := by
  have hseq : projectorResponse μ = binomialTransform (scaledRadialCoeff μ) := by
    funext d
    exact projectorResponse_eq_binomial_sum μ d
  rw [hseq, forwardDifferences_binomialTransform]

/-- Exact inverse radial/projector bridge, for every complex parameter and
every finite index. -/
theorem scaledRadialCoeff_eq_inverse_projector_sum (μ : ℂ) (k : ℕ) :
    scaledRadialCoeff μ k = ∑ d ∈ range (k + 1),
      (-1 : ℂ) ^ (k - d) * (k.choose d : ℂ) * projectorResponse μ d := by
  rw [inverse_binomialTransform (scaledRadialCoeff μ) k]
  apply sum_congr rfl
  intro d _
  rw [projectorResponse_eq_binomial_sum]
  rfl

end HilbertPolya.DualFaceBinomialInversion
