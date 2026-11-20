import Drk.Papers.NoFreeParameters.ArithmeticCharacterChannels

open Drk.FPL.ArithmeticCharacterChannels

#print axioms channelMatrix_mul
#print axioms channelMatrix_det
#print axioms characterInvolution_square
#print axioms evenProjection_formula
#print axioms oddProjection_formula
#print axioms projections_sum
#print axioms evenProjection_idempotent
#print axioms oddProjection_idempotent
#print axioms projections_orthogonal
#print axioms projections_self_adjoint
#print axioms characterInvolution_self_adjoint
#print axioms channelMatrix_even
#print axioms channelMatrix_odd
#print axioms channelMatrix_commutes_character
#print axioms localEulerPolynomial
#print axioms channelMatrix_reversal
#print axioms channelCharacter_involutive
#print axioms channelReflection_involutive
#print axioms channelReflection_commutes_character
#print axioms channelReflection_even_readout
#print axioms channelReflection_odd_readout
#print axioms reflection_product
#print axioms reflection_involutive
#print axioms product_coefficient_reflection
#print axioms determinantReflection_formula
#print axioms corrected_determinant_reflection
#print axioms relative_reflection
#print axioms reflection_gauge
#print axioms evenCompletionCoefficient_reversal
#print axioms oddCompletionCoefficient_reversal
#print axioms completionReflection_involutive
#print axioms completionChannels_det
#print axioms completionDeterminantReflection
#print axioms geometric_reflection_eq_corrected_determinant
#print axioms geometric_even_relative_reflection
#print axioms diagonalFlow_det

-- Split and inert unramified character values give different Euler factors.
example (x : ℂ) : (1 - x • channelMatrix 1 1).det = (1 - x) ^ 2 := by
  rw [localEulerPolynomial]
  ring

example (x : ℂ) : (1 - x • channelMatrix 1 (-1)).det = 1 - x ^ 2 := by
  rw [localEulerPolynomial]
  ring

-- The identity coefficient is the unweighted spectral reversal.
example (f : ℝ → ℂ) : phaseReflection (fun _ => 1) f = fun t => f (-t) := by
  funext t
  simp [phaseReflection]

-- The determinant's reflection reverses once, and composing a second reversal
-- yields the product multiplier instead of another reflection.
example (a b f : ℝ → ℂ) :
    determinantReflection a b (phaseReflection (fun _ => 1) f) =
      phaseMultiply (fun t => a t * b t) f := by
  rw [determinantReflection_formula, reflection_product]
  simp
