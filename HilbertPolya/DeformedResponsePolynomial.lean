import HilbertPolya.DeformedLeadingStiffness
import HilbertPolya.DeformedNewtonCoefficients
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
Actual polynomial realization of the deformed response and its Newton
coefficients. Evaluation agrees with the constructed complex response at
every parameter. Their top coefficients are the reciprocal factorial/product
sequence; nonzero stiffness gives exact degree, rather than merely a named
candidate for the leading coefficient. Polynomial degree and leading data
do not replace the full lower-coefficient flux equations.
-/

noncomputable section
namespace HilbertPolya.DeformedResponsePolynomial

open Finset Polynomial
open HilbertPolya.DeformedProjectorHardy
open HilbertPolya.DeformedNewtonCoefficients
open HilbertPolya.DeformedLeadingStiffness
open HilbertPolya.DeformedBinomialBridge

/-- The canonical response recurrence in the polynomial ring. All division
is by scalar stiffness constants, never by the polynomial variable. -/
def responsePolynomial (s : ℕ → ℝ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => C ((2 * (s 0 : ℂ))⁻¹) * (X + C (2 * (s 0 : ℂ)))
  | d + 2 =>
      C ((((d : ℂ) + 3) * (s (d + 1) : ℂ))⁻¹) *
        (X * responsePolynomial s (d + 1) +
          C (((d : ℂ) + 1) * (s d : ℂ) + ((d : ℂ) + 3) * (s (d + 1) : ℂ)) *
            responsePolynomial s (d + 1) -
          C (((d : ℂ) + 1) * (s d : ℂ)) * responsePolynomial s d)

@[simp] theorem responsePolynomial_zero (s : ℕ → ℝ) :
    responsePolynomial s 0 = 1 := rfl

theorem responsePolynomial_one (s : ℕ → ℝ) :
    responsePolynomial s 1 =
      C ((2 * (s 0 : ℂ))⁻¹) * (X + C (2 * (s 0 : ℂ))) := rfl

theorem responsePolynomial_succ_succ (s : ℕ → ℝ) (d : ℕ) :
    responsePolynomial s (d + 2) =
      C ((((d : ℂ) + 3) * (s (d + 1) : ℂ))⁻¹) *
        (X * responsePolynomial s (d + 1) +
          C (((d : ℂ) + 1) * (s d : ℂ) + ((d : ℂ) + 3) * (s (d + 1) : ℂ)) *
            responsePolynomial s (d + 1) -
          C (((d : ℂ) + 1) * (s d : ℂ)) * responsePolynomial s d) := rfl

/-- Polynomial evaluation recovers the actual response, without any
nonvanishing or positivity premise. -/
theorem eval_responsePolynomial (s : ℕ → ℝ) (μ : ℂ) (d : ℕ) :
    (responsePolynomial s d).eval μ = deformedResponse s μ d := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [responsePolynomial_one, deformedResponse_one]
    simp only [eval_mul, eval_C, eval_add, eval_X, div_eq_mul_inv]
    ring
  | more d hd hd1 =>
    rw [responsePolynomial_succ_succ, deformedResponse_succ_succ]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, hd, hd1, div_eq_mul_inv]
    ring

/-- The recurrence raises degree by at most one at each step. -/
theorem natDegree_responsePolynomial_le (s : ℕ → ℝ) (d : ℕ) :
    (responsePolynomial s d).natDegree ≤ d := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [responsePolynomial_one]
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_add_le_of_degree_le natDegree_X_le
    rw [natDegree_C]
    omega
  | more d hd hd1 =>
    rw [responsePolynomial_succ_succ]
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_add_le_of_degree_le
      · have hh := natDegree_mul_le_of_le (p := (X : Polynomial ℂ)) natDegree_X_le hd1
        exact hh.trans (by omega)
      · exact (natDegree_C_mul_le _ _).trans (hd1.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans (hd.trans (by omega))

/-- The actual degree-indexed coefficient equals the scalar factorial/product
formula, even when a zero stiffness lowers the polynomial degree. -/
theorem coeff_responsePolynomial_top (s : ℕ → ℝ) (d : ℕ) :
    (responsePolynomial s d).coeff d = (leadingNewtonCoeff s d : ℂ) := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [responsePolynomial_one, coeff_C_mul, coeff_add]
    simp only [coeff_X_one, coeff_C_succ, add_zero, mul_one]
    rw [leadingNewtonCoeff_one]
    push_cast
    exact (one_div _).symm
  | more d _ hd1 =>
    have hnext : (responsePolynomial s (d + 1)).coeff (d + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_responsePolynomial_le s (d + 1)).trans_lt
        (by omega))
    have hprev : (responsePolynomial s d).coeff (d + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_responsePolynomial_le s d).trans_lt
        (by omega))
    rw [responsePolynomial_succ_succ]
    simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_mul, hnext, hprev,
      mul_zero, add_zero, sub_zero, hd1]
    rw [leadingNewtonCoeff_succ s (d + 1)]
    push_cast
    ring

/-- Newton coefficients realized as actual polynomials via inverse binomial
transformation of the response polynomials. -/
def newtonPolynomial (s : ℕ → ℝ) (k : ℕ) : Polynomial ℂ :=
  ∑ d ∈ range (k + 1),
    C ((-1 : ℂ) ^ (k - d) * (k.choose d : ℂ)) * responsePolynomial s d

@[simp] theorem newtonPolynomial_zero (s : ℕ → ℝ) :
    newtonPolynomial s 0 = 1 := by
  simp [newtonPolynomial]

/-- Evaluation identifies the polynomial with the actual finite-difference
Newton coefficient, rather than an independently prescribed target. -/
theorem eval_newtonPolynomial (s : ℕ → ℝ) (μ : ℂ) (k : ℕ) :
    (newtonPolynomial s k).eval μ = deformedNewtonCoeff s μ k := by
  rw [deformedNewtonCoeff_eq_inverse_sum]
  simp [newtonPolynomial, eval_finset_sum, eval_responsePolynomial]

/-- Lower response degrees cannot increase the Newton polynomial's degree. -/
theorem natDegree_newtonPolynomial_le (s : ℕ → ℝ) (k : ℕ) :
    (newtonPolynomial s k).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [newtonPolynomial, finset_sum_coeff, coeff_C_mul]
  apply sum_eq_zero
  intro d hd
  have hdn : (responsePolynomial s d).natDegree < n := by
    have := natDegree_responsePolynomial_le s d
    have := mem_range.mp hd
    omega
  rw [coeff_eq_zero_of_natDegree_lt hdn, mul_zero]

/-- Only the newest response polynomial contributes at degree `k`; its
binomial coefficient is exactly one. -/
theorem coeff_newtonPolynomial_top (s : ℕ → ℝ) (k : ℕ) :
    (newtonPolynomial s k).coeff k = (leadingNewtonCoeff s k : ℂ) := by
  simp only [newtonPolynomial, finset_sum_coeff, coeff_C_mul]
  rw [sum_range_succ]
  have hsum : (∑ d ∈ range k,
      (-1 : ℂ) ^ (k - d) * (k.choose d : ℂ) * (responsePolynomial s d).coeff k) = 0 := by
    apply sum_eq_zero
    intro d hd
    have hdk : (responsePolynomial s d).natDegree < k :=
      (natDegree_responsePolynomial_le s d).trans_lt (mem_range.mp hd)
    rw [coeff_eq_zero_of_natDegree_lt hdk, mul_zero]
  rw [hsum]
  simp [coeff_responsePolynomial_top]

theorem natDegree_responsePolynomial (s : ℕ → ℝ) (hs : ∀ d, s d ≠ 0) (d : ℕ) :
    (responsePolynomial s d).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_responsePolynomial_le s d)
  rw [coeff_responsePolynomial_top]
  exact Complex.ofReal_ne_zero.mpr (leadingNewtonCoeff_ne_zero s hs d)

theorem natDegree_newtonPolynomial (s : ℕ → ℝ) (hs : ∀ d, s d ≠ 0) (k : ℕ) :
    (newtonPolynomial s k).natDegree = k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_newtonPolynomial_le s k)
  rw [coeff_newtonPolynomial_top]
  exact Complex.ofReal_ne_zero.mpr (leadingNewtonCoeff_ne_zero s hs k)

theorem leadingCoeff_responsePolynomial (s : ℕ → ℝ) (hs : ∀ d, s d ≠ 0) (d : ℕ) :
    (responsePolynomial s d).leadingCoeff = (leadingNewtonCoeff s d : ℂ) := by
  rw [← coeff_natDegree, natDegree_responsePolynomial s hs, coeff_responsePolynomial_top]

theorem leadingCoeff_newtonPolynomial (s : ℕ → ℝ) (hs : ∀ d, s d ≠ 0) (k : ℕ) :
    (newtonPolynomial s k).leadingCoeff = (leadingNewtonCoeff s k : ℂ) := by
  rw [← coeff_natDegree, natDegree_newtonPolynomial s hs, coeff_newtonPolynomial_top]

/-- Stiffness recovery now uses the genuine leading coefficients of the
actual Newton polynomials. -/
theorem stiffness_from_actual_leadingCoeff (s : ℕ → ℝ) (hs : ∀ d, s d ≠ 0) (k : ℕ) :
    (newtonPolynomial s k).leadingCoeff /
      (((k : ℂ) + 2) * (newtonPolynomial s (k + 1)).leadingCoeff) = (s k : ℂ) := by
  rw [leadingCoeff_newtonPolynomial s hs, leadingCoeff_newtonPolynomial s hs]
  exact_mod_cast stiffness_from_leadingNewtonCoeff s hs k

/-- At zero spectral parameter, every normalized response coefficient is
one when the stiffness is positive. -/
theorem responsePolynomial_eval_zero (s : ℕ → ℝ) (hs : ∀ d, 0 < s d) (d : ℕ) :
    (responsePolynomial s d).eval 0 = 1 := by
  rw [eval_responsePolynomial]
  have hseq : (fun _ : ℕ => (1 : ℂ)) = deformedResponse s 0 := by
    apply deformedResponse_unique s hs 0 _ rfl
    intro n
    unfold deformedCoefficient
    ring
  exact (congrFun hseq d).symm

/-- Every positive-degree Newton polynomial has zero constant coefficient. -/
theorem newtonPolynomial_eval_zero (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (k : ℕ) (hk : 0 < k) :
    (newtonPolynomial s k).eval 0 = 0 := by
  rw [eval_newtonPolynomial]
  have hseq : deformedResponse s 0 = fun _ : ℕ => (1 : ℂ) := by
    funext d
    exact (eval_responsePolynomial s 0 d).symm.trans (responsePolynomial_eval_zero s hs d)
  unfold deformedNewtonCoeff
  rw [hseq]
  cases k with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply, fwdDiff_const,
      Function.iterate_fixed (fwdDiff_const (1 : ℕ) (0 : ℂ)) k]

/-- Equivalent coefficient form of the zero-parameter normalization. -/
theorem coeff_newtonPolynomial_zero (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (k : ℕ) (hk : 0 < k) :
    (newtonPolynomial s k).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  exact newtonPolynomial_eval_zero s hs k hk

end HilbertPolya.DeformedResponsePolynomial
