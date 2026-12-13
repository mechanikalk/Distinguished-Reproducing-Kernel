import PrimeSeventyCode
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Degree of a polynomial on the seventy-coordinate model

Each fixed representative consists of linear combinations of the powers
from zero through sixty-nine of the signed response. Substituting those
polynomials multiplies the total degree by at most sixty-nine.
-/

namespace CompactDualSpectrum.Readout

open CompactDualSpectrum.GridComparison
open Polynomial

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- Substitution by univariate polynomials of uniformly bounded degree.
The estimate also covers the cases where coefficients cancel. -/
theorem substitution_degree {σ : Type*} (A : MvPolynomial σ ℂ) (v : σ → Polynomial ℂ)
    {D : ℕ} (hv : ∀ i, (v i).natDegree ≤ D) :
    (A.eval₂ C v).natDegree ≤ D * A.totalDegree := by
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i ∈ m.support, D * m i := by
      apply Finset.sum_le_sum
      intro i _
      rw [Nat.mul_comm D]
      exact natDegree_pow_le.trans (Nat.mul_le_mul_left (m i) (hv i))
    _ = D * (∑ i ∈ m.support, m i) := (Finset.mul_sum _ _ _).symm
    _ ≤ D * A.totalDegree := Nat.mul_le_mul_left D (MvPolynomial.le_totalDegree hm)

/-- The polynomial for one Fourier coordinate. -/
noncomputable def coordinate (k : Fin 70) : Polynomial ℂ :=
  ∑ j : Fin 70, C (Seventy.ζ ^ (j.val * k.val)) * X ^ j.val

theorem coordinate_degree (k : Fin 70) : (coordinate k).natDegree ≤ 69 := by
  unfold coordinate
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ j.isLt

theorem coordinate_eval (x : P256.E.Point) (k : Fin 70) :
    (coordinate k).eval (Direct.tag 2 x) = Seventy.vector x k := by
  rw [coordinate, eval_finset_sum, Seventy.vector, Seventy.dft_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, eval_pow, eval_X, Seventy.raw_power, mul_comm]

theorem pullback (A : MvPolynomial (Fin 70) ℂ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 69 * A.totalDegree ∧
      ∀ x : P256.E.Point, P.eval (Direct.tag 2 x) = MvPolynomial.eval (Seventy.vector x) A := by
  refine ⟨A.eval₂ C coordinate, substitution_degree A coordinate coordinate_degree, ?_⟩
  intro x
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
  simp only [eval_finset_sum, eval_mul, eval_C, eval_prod, eval_pow, coordinate_eval]

#print axioms substitution_degree
#print axioms coordinate_degree
#print axioms coordinate_eval
#print axioms pullback

end CompactDualSpectrum.Readout
