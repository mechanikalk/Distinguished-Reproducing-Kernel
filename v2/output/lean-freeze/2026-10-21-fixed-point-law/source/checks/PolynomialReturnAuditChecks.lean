import Drk.Papers.NoFreeParameters.PolynomialReturnAudit

noncomputable section
open Drk.FPL.PolynomialReturnAudit

#print axioms rotationBlock_of_cubic
#print axioms sectorReturn_eq_polynomial
#print axioms sectorReturn_mul
#print axioms sectorReturn_gram
#print axioms sectorReturn_unitary
#print axioms sectorReturn_unitary_iff
#print axioms powers_reduce
#print axioms linearTaylor_gram
#print axioms linearTaylor_not_unitary
#print axioms quadraticTaylor_gram
#print axioms quadraticTaylor_not_unitary
#print axioms kernel_return_of_coefficients

-- A concrete circle parametrization gives an exact three-term polynomial
-- return directly from skewness and the cubic, without requiring Q² = -I.
example {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℂ)
    (hQ : Q.conjTranspose = -Q) (hcube : Q ^ 3 = -Q) (t : ℝ) :
    (polynomialReturn Q 1 (Real.sin t) (1 - Real.cos t)).conjTranspose *
      polynomialReturn Q 1 (Real.sin t) (1 - Real.cos t) = 1 := by
  have h := rotationBlock_of_cubic Q hQ hcube
  have hcircle : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hR := sectorReturn_unitary Q (-(Q * Q)) h (Real.cos t) (Real.sin t) 1
    hcircle (by norm_num)
  simpa only [sectorReturn_eq_polynomial Q (-(Q * Q)) h] using hR
