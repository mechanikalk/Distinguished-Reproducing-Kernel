import Drk.Papers.NoFreeParameters.FiniteReturnSelection

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Drk.FPL Drk.FPL.KernelJetCarrier Drk.FPL.CommutatorSelection
open Drk.FPL.FiniteReturnSelection

#print axioms unitary_of_unitary_power
#print axioms unitary_of_finite_kernel_return
#print axioms quadratic_of_finite_kernel_return
#print axioms dimension_two_of_finite_kernel_return
#print axioms higher_dimension_finite_local_defect
#print axioms higher_dimension_finite_kernel_defect

-- Finite return is an endpoint condition: no intermediate exact kernel
-- equations, quadratic, determinant, or nonzero-generator premises occur.
example (compact : Bool) (m r : ℕ) (hr : 0 < r)
    (u v : Fin (m + 2) → ℂ)
    (hreturn : ∀ z w,
      kernel compact (m + 3) (((tangentGenerator u v) ^ r).mulVec z)
        (((tangentGenerator u v) ^ r).mulVec w) = kernel compact (m + 3) z w) :
    m + 2 = 2 :=
  dimension_two_of_finite_kernel_return compact u v r hr hreturn

-- CH3: any finite positive number of repetitions still has an actual
-- kernel defect in every positive-radius ball, on either signed branch.
example (compact : Bool) (u v : Fin 3 → ℂ) (r : ℕ) (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z w, ‖z‖ < ε ∧ ‖w‖ < ε ∧
      kernel compact 4 (((tangentGenerator u v) ^ r).mulVec z)
        (((tangentGenerator u v) ^ r).mulVec w) ≠ kernel compact 4 z w :=
  higher_dimension_finite_local_defect compact (m := 1) (by omega) u v r hr ε hε

-- The algebraic obstruction is valid for arbitrary finite carriers and any
-- skew-Hermitian Q, independent of the special single-pair dimension theorem.
example {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℂ)
    (hskew : Q.conjTranspose = -Q)
    (htwo : (Q ^ 2).conjTranspose * Q ^ 2 = 1) :
    Q * Q = -1 := by
  have hunit := unitary_of_unitary_power Q hskew 2 (by omega) htwo
  calc
    _ = -(Q.conjTranspose * Q) := by rw [hskew, neg_mul, neg_neg]
    _ = -1 := by rw [hunit]
