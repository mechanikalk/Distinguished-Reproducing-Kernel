import Drk.Papers.NoFreeParameters.CayleyPairReturn

noncomputable section
open Drk.FPL.CayleyPairReturn Drk.FPL.PolynomialReturnAudit

#print axioms denominator_inverse
#print axioms cayley_eq_sector
#print axioms cayley_inverse_representation
#print axioms cayley_equation
#print axioms cayley_unitary
#print axioms cayley_kernel_return
#print axioms cayley_zero
#print axioms cayley_one
#print axioms cayley_mul
#print axioms cayley_inverse
#print axioms cayley_mul_boundary
#print axioms cayley_commutes_generator
#print axioms cayley_regenerates_generator
#print axioms cayley_unitary_covariance
#print axioms sharedReturn_rotationBlock
#print axioms cayley_sharedReturn_one

-- The explicit denominator inverse follows from the original skew/cubic
-- hypotheses, using the projection constructed in PolynomialReturnAudit.
example {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℂ)
    (hQ : Q.conjTranspose = -Q) (hcube : Q ^ 3 = -Q) (t : ℝ) :
    denominatorInverse Q t * cayleyDenominator Q t = 1 ∧
      cayleyDenominator Q t * denominatorInverse Q t = 1 :=
  denominator_inverse Q (-(Q * Q)) (rotationBlock_of_cubic Q hQ hcube) t

-- Two quarter-turn parameters compose at the boundary of the finite chart.
example {n : Type*} [Fintype n] [DecidableEq n] (Q P : Matrix n n ℂ)
    (h : RotationBlock Q P) :
    cayleyReturn Q 1 * cayleyReturn Q 1 = 1 - (2 : ℂ) • P :=
  cayley_mul_boundary Q P h 1 1 (by norm_num)
