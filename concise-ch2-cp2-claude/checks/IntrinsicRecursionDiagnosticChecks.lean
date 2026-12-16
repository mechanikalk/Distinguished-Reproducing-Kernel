import Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecursion
import Drk.Papers.NoFreeParameters.BackwardReturnSelection

/-!
A dense CH3 diagnostic for the full intrinsic Q = A + trace(A) I.
It has nonzero off-diagonal coupling, no nonzero vector with zero first
response, and an exact geometric flow of the explicit canonical kernel.
The calculated Q does not have a scalar quadratic. This tests geometric
recursion and its first-response carrier, not a complete DRK realization.
-/

noncomputable section
namespace Drk.FPL.IntrinsicRecursionDiagnosticChecks

open KernelJetCarrier KernelJetGenerator CommutatorSelection

private def u : Fin 3 → ℂ := ![1, 1, 1]
private def v : Fin 3 → ℂ := fun _ => -Complex.I / 6
private def Q : Matrix (Fin 3) (Fin 3) ℂ := tangentGenerator u v

private theorem q_eq : Q =
    !![4 * Complex.I / 3, Complex.I / 3, Complex.I / 3;
       Complex.I / 3, 4 * Complex.I / 3, Complex.I / 3;
       Complex.I / 3, Complex.I / 3, 4 * Complex.I / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, tangentGenerator, pairBlock, u, v, Matrix.trace, Matrix.diag,
      Fin.sum_univ_succ, Complex.ext_iff]

private def leftInverse : Matrix (Fin 3) (Fin 3) ℂ :=
    !![-5 * Complex.I / 6, Complex.I / 6, Complex.I / 6;
       Complex.I / 6, -5 * Complex.I / 6, Complex.I / 6;
       Complex.I / 6, Complex.I / 6, -5 * Complex.I / 6]

private theorem leftInverse_mul : leftInverse * Q = 1 := by
  rw [q_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leftInverse, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff]

/-- The full trace term is retained; no nonzero vector is invisible to
its first response. -/
theorem dense_full_generator :
    Q.trace = 4 * Complex.I ∧
    (∀ i j : Fin 3, i ≠ j → Q i j ≠ 0) ∧
    (∀ x : Fin 3 → ℂ, Q.mulVec x = 0 → x = 0) := by
  constructor
  · rw [q_eq]
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, Complex.ext_iff]
  constructor
  · intro i j _hij
    rw [q_eq]
    fin_cases i <;> fin_cases j <;>
      norm_num [Complex.ext_iff]
  · intro x hx
    have h := congrArg (fun y => leftInverse.mulVec y) hx
    simpa [Matrix.mulVec_mulVec, leftInverse_mul] using h

/-- A nonzero off-diagonal entry of Q² excludes every scalar quadratic. -/
theorem no_scalar_quadratic (c : ℂ) : Q * Q ≠ c • 1 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h
  rw [q_eq] at h01
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] at h01

/-- Every point and every time use the same nonprojectively preserved kernel. -/
theorem exact_kernel_flow (compact : Bool) (p : ℕ) (t : ℝ) (z w : Fin 3 → ℂ) :
    kernel compact p ((flow Q t).mulVec z) ((flow Q t).mulVec w) =
      kernel compact p z w :=
  commutator_flow_preserves_kernel compact p u v z w t

/-- Recomputing Q from the moved dense pair preserves that same full Q and
its exact kernel return at every recursive evaluation. -/
theorem dense_recursive_return (compact : Bool) (p : ℕ) (t : ℝ) (m : ℕ) :
    IntrinsicGeneratorRecursion.pairGenerator
      ((IntrinsicGeneratorRecursion.pairStep t)^[m] (u, v)) = Q ∧
    (∀ z w : Fin 3 → ℂ,
      kernel compact p
        ((flow (IntrinsicGeneratorRecursion.pairGenerator
          ((IntrinsicGeneratorRecursion.pairStep t)^[m] (u, v))) t).mulVec z)
        ((flow (IntrinsicGeneratorRecursion.pairGenerator
          ((IntrinsicGeneratorRecursion.pairStep t)^[m] (u, v))) t).mulVec w) =
        kernel compact p z w) := by
  exact ⟨IntrinsicGeneratorRecursion.recursive_generator t (u, v) m,
    IntrinsicGeneratorRecursion.recursive_full_kernel_return compact p t (u, v) m⟩

/-- This same exact recursive flow cannot have a nontrivial common real
two-term form. Such a form would force the scalar square already excluded. -/
theorem no_nontrivial_twoTerm_flow (t a b : ℝ) (hb : b ≠ 0) :
    flow Q t ≠ BackwardReturnSelection.twoTerm Q a b := by
  intro h
  have hunit := flow_unitary Q (tangentGenerator_skew u v) t
  rw [h] at hunit
  exact no_scalar_quadratic _
    (BackwardReturnSelection.quadratic_of_twoTerm_unitary Q
      (tangentGenerator_skew u v) hb hunit)

#print axioms dense_full_generator
#print axioms no_scalar_quadratic
#print axioms exact_kernel_flow
#print axioms dense_recursive_return
#print axioms no_nontrivial_twoTerm_flow

end Drk.FPL.IntrinsicRecursionDiagnosticChecks
