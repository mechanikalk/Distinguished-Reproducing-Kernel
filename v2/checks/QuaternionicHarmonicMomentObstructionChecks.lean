import Drk.Papers.NoFreeParameters.QuaternionicHarmonicMomentObstruction

/-! Exact checks for the finite harmonic-moment certificate. The polynomial
decomposition and scalar measure identities remain explicit; no quaternionic
value-valued reproduction is replaced by a real scalar convolution. -/

noncomputable section
open Drk.FPL.QuaternionicHarmonicMomentObstruction

-- The cubic diagonal fixes a POSITIVE radial-multiplicity block. Its failure
-- is exact reproduction with the same moments, not failure of positivity.
example : (coefficientBlock 3 (3 / 2) 1).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [coefficientBlock, Matrix.conjTranspose_apply]
  · intro x
    simp [coefficientBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0), sq_nonneg (3 / 2 * x 0 + x 1)]

-- The same positive block misses the identity by exactly the stated amount.
example :
    ((coefficientBlock 3 (3 / 2) 1 * radialMoment * coefficientBlock 3 (3 / 2) 1) -
      coefficientBlock 3 (3 / 2) 1) 0 0 = (-3 / 16 : ℝ) := by
  apply forced_block_defect
  intro t ht
  dsimp [diagonal]
  ring

-- There IS a degree-one block reproducing with these moments. Its diagonal
-- has slope eight, so the equations do not reject every positive polynomial.
example :
    coefficientBlock 8 0 0 * radialMoment * coefficientBlock 8 0 0 =
      coefficientBlock 8 0 0 ∧
    diagonal 8 0 0 0 0 1 ≠ (1 + (1 : ℝ)) ^ 3 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [coefficientBlock, radialMoment, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [diagonal]

-- The higher harmonic equations allow their nonzero projections. Their
-- diagonal contributions have not been discarded as an extra assumption.
example : (24 : ℝ) ^ 2 = 24 * 24 ∧ (32 : ℝ) ^ 2 = 32 * 32 ∧
    diagonal 0 0 0 24 0 1 = 19 ∧ diagonal 0 0 0 0 32 1 = 17 := by
  norm_num [diagonal]

-- Full radial mixing and both higher harmonic coefficients remain arbitrary
-- until positivity, exact reproduction, and the common diagonal are applied.
example (a b c d e : ℝ)
    (hd : ∀ t : ℝ, 0 ≤ t → diagonal a b c d e t = (1 + t) ^ 3)
    (hp : (coefficientBlock a b c).PosSemidef)
    (hr : coefficientBlock a b c * radialMoment * coefficientBlock a b c =
      coefficientBlock a b c)
    (h₂ : d ^ 2 = 24 * d) (h₃ : e ^ 2 = 32 * e) : False :=
  no_harmonic_reproduction a b c d e hd hp hr h₂ h₃

#print axioms diagonal_coefficients
#print axioms forced_block_defect
#print axioms no_harmonic_reproduction
