import PrimePolynomialCompression
import PrimeAlternatingMoment
import PrimeMomentBound
import Mathlib.Algebra.Polynomial.Derivative

/-!
The first derivative at −1 is a signed harmonic moment of the canonical
degree < n polynomial, taken before imposing X^n = 1. For odd n this is a
sample on the circle outside the n-point grid.
-/

open Polynomial Finset
namespace CompactDualSpectrum

private theorem derivative_at_neg_one (s : Finset ℕ) :
    (derivative (∑ k ∈ s, (X : ℤ[X]) ^ k)).eval (-1) =
      ∑ k ∈ s, (k : ℤ) * (-1 : ℤ) ^ (k + 1) := by
  change evalRingHom (-1 : ℤ) _ = _
  rw [derivative_sum, map_sum]
  apply sum_congr rfl
  intro k _
  rw [derivative_X_pow, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  cases k with
  | zero => simp
  | succ k => simp [pow_succ]

theorem derivative_coprimalityPolynomial (n : ℕ) :
    (derivative (coprimalityPolynomial n)).eval (-1) = primeAlternatingMoment n :=
  derivative_at_neg_one _

theorem prime_iff_signed_moment {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    n.Prime ↔ 2 * (derivative (coprimalityPolynomial n)).eval (-1) = 1 - (n : ℤ) := by
  rw [derivative_coprimalityPolynomial, two_mul_primeAlternatingMoment_odd hn ho]
  refine ⟨prod_one_sub_primeFactors_of_prime, fun he ↦ ?_⟩
  by_contra hc
  have h := abs_prod_one_sub_primeFactors_lt hn hc
  rw [he, abs_of_nonpos (by omega)] at h
  omega

theorem prime_iff_derivative_match {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    n.Prime ↔ (derivative (coprimalityPolynomial n)).eval (-1) =
      (derivative (fullResiduePolynomial n)).eval (-1) := by
  have hfull : 2 * (derivative (fullResiduePolynomial n)).eval (-1) = 1 - (n : ℤ) := by
    rw [fullResiduePolynomial, derivative_at_neg_one,
      sum_erase_eq_sub (mem_range.mpr (show 0 < n by omega))]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact two_mul_alternating_sum_odd ho
  rw [prime_iff_signed_moment hn ho, ← hfull]
  omega

/-- Exact evaluation on odd semiprimes discloses the sum of their two factors.
The factors are then the roots of T² − (p+q)T + n. -/
theorem semiprime_sum_of_signed_moment {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (ho : Odd (p * q)) :
    (p : ℤ) + q = ((p * q : ℕ) : ℤ) + 1 -
      2 * (derivative (coprimalityPolynomial (p * q))).eval (-1) := by
  have h : 1 < p * q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
  rw [derivative_coprimalityPolynomial, two_mul_primeAlternatingMoment_odd h ho,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    singleton_union, prod_insert (by simpa using hne), prod_singleton, Nat.cast_mul]
  ring

end CompactDualSpectrum

#print axioms CompactDualSpectrum.derivative_coprimalityPolynomial
#print axioms CompactDualSpectrum.prime_iff_signed_moment
#print axioms CompactDualSpectrum.prime_iff_derivative_match
#print axioms CompactDualSpectrum.semiprime_sum_of_signed_moment
