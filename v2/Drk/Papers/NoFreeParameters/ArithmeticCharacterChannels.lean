import Drk.Papers.NoFreeParameters.ArithmeticGammaFactorization
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
Finite algebra for a proposed pair of arithmetic character channels.

The involution and its projections are constructed on a new `Fin 2` channel
space. They are not extracted from the existing scalar geometric kernel.
The determinant identities describe the determinant line of this finite
channel space, not a reducing subspace of the geometric representation or
the exterior square of an infinite-dimensional function space.

The reflection identities below act on unrestricted scalar functions.
They assert no analytic Hilbert-space realization, actual arithmetic
functional equation, geometric transport, or equality of Casimirs.
-/

noncomputable section
namespace Drk.FPL.ArithmeticCharacterChannels

open Matrix
open Drk.FPL.ArithmeticGammaFactorization

/-- The two scalar channel coefficients, before any spectral realization. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.channelMatrix
def channelMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, 0; 0, b]

-- Review role: SUPPORT | ArithmeticCharacterChannels.channelMatrix_mul
theorem channelMatrix_mul (a b c d : ℂ) :
    channelMatrix a b * channelMatrix c d = channelMatrix (a * c) (b * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [channelMatrix, Matrix.mul_apply, Fin.sum_univ_two]

-- Review role: SUPPORT | ArithmeticCharacterChannels.channelMatrix_one
theorem channelMatrix_one : channelMatrix 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [channelMatrix]

-- Review role: SUPPORT | ArithmeticCharacterChannels.channelMatrix_zero
theorem channelMatrix_zero : channelMatrix 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [channelMatrix]

/-- This product is the induced coefficient on the one-dimensional determinant line. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.channelMatrix_det
theorem channelMatrix_det (a b : ℂ) : (channelMatrix a b).det = a * b := by
  simp [channelMatrix, Matrix.det_fin_two]

/-- The specified character involution of the new two-channel model. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.characterInvolution
def characterInvolution : Matrix (Fin 2) (Fin 2) ℂ := channelMatrix 1 (-1)

/-- Projection to the first character channel. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.evenProjection
def evenProjection : Matrix (Fin 2) (Fin 2) ℂ := channelMatrix 1 0

/-- Projection to the second character channel. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.oddProjection
def oddProjection : Matrix (Fin 2) (Fin 2) ℂ := channelMatrix 0 1

-- Review role: BRIDGE | ArithmeticCharacterChannels.characterInvolution_square
theorem characterInvolution_square : characterInvolution * characterInvolution = 1 := by
  rw [characterInvolution, channelMatrix_mul]
  norm_num
  exact channelMatrix_one

-- Review role: BRIDGE | ArithmeticCharacterChannels.evenProjection_formula
theorem evenProjection_formula :
    evenProjection = (1 / 2 : ℂ) • (1 + characterInvolution) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [evenProjection, characterInvolution, channelMatrix]

-- Review role: BRIDGE | ArithmeticCharacterChannels.oddProjection_formula
theorem oddProjection_formula :
    oddProjection = (1 / 2 : ℂ) • (1 - characterInvolution) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oddProjection, characterInvolution, channelMatrix]

-- Review role: BRIDGE | ArithmeticCharacterChannels.projections_sum
theorem projections_sum : evenProjection + oddProjection = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenProjection, oddProjection, channelMatrix]

-- Review role: BRIDGE | ArithmeticCharacterChannels.evenProjection_idempotent
theorem evenProjection_idempotent : evenProjection * evenProjection = evenProjection := by
  simp [evenProjection, channelMatrix_mul]

-- Review role: BRIDGE | ArithmeticCharacterChannels.oddProjection_idempotent
theorem oddProjection_idempotent : oddProjection * oddProjection = oddProjection := by
  simp [oddProjection, channelMatrix_mul]

-- Review role: BRIDGE | ArithmeticCharacterChannels.projections_orthogonal
theorem projections_orthogonal :
    evenProjection * oddProjection = 0 ∧ oddProjection * evenProjection = 0 := by
  simp [evenProjection, oddProjection, channelMatrix_mul, channelMatrix_zero]

-- Review role: BRIDGE | ArithmeticCharacterChannels.projections_self_adjoint
theorem projections_self_adjoint :
    evenProjection.conjTranspose = evenProjection ∧
      oddProjection.conjTranspose = oddProjection := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [evenProjection, oddProjection, channelMatrix, Matrix.conjTranspose_apply]

-- Review role: BRIDGE | ArithmeticCharacterChannels.characterInvolution_self_adjoint
theorem characterInvolution_self_adjoint :
    characterInvolution.conjTranspose = characterInvolution := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [characterInvolution, channelMatrix, Matrix.conjTranspose_apply]

-- Review role: BRIDGE | ArithmeticCharacterChannels.channelMatrix_even
theorem channelMatrix_even (a b : ℂ) :
    channelMatrix a b * evenProjection = a • evenProjection := by
  rw [evenProjection, channelMatrix_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [channelMatrix]

-- Review role: BRIDGE | ArithmeticCharacterChannels.channelMatrix_odd
theorem channelMatrix_odd (a b : ℂ) :
    channelMatrix a b * oddProjection = b • oddProjection := by
  rw [oddProjection, channelMatrix_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [channelMatrix]

-- Review role: BRIDGE | ArithmeticCharacterChannels.channelMatrix_commutes_character
theorem channelMatrix_commutes_character (a b : ℂ) :
    channelMatrix a b * characterInvolution = characterInvolution * channelMatrix a b := by
  simp [characterInvolution, channelMatrix_mul]

/-- The unramified finite Euler polynomial for eigenvalues `1` and `χ`.
No assertion identifies these matrices with arithmetic Frobenius. At the
ramified prime, the relevant inertia-invariant space must be supplied
separately; setting `χ = 0` does not construct an invertible Frobenius action. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.localEulerPolynomial
theorem localEulerPolynomial (χ x : ℂ) :
    (1 - x • channelMatrix 1 χ).det = (1 - x) * (1 - χ * x) := by
  rw [Matrix.det_fin_two]
  change (1 - x * 1) * (1 - x * χ) - (0 - x * 0) * (0 - x * 0) = _
  ring

/-- A matrix reflection reverses twice whenever each scalar channel does. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.channelMatrix_reversal
theorem channelMatrix_reversal (a b : ℝ → ℂ)
    (ha : ∀ t, a t * a (-t) = 1) (hb : ∀ t, b t * b (-t) = 1) (t : ℝ) :
    channelMatrix (a t) (b t) * channelMatrix (a (-t)) (b (-t)) = 1 := by
  rw [channelMatrix_mul, ha t, hb t, channelMatrix_one]

/-- The new two-channel reflection on vector-valued functions. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.channelReflection
def channelReflection (a b : ℝ → ℂ) (f : ℝ → Fin 2 → ℂ) : ℝ → Fin 2 → ℂ :=
  fun t => channelMatrix (a t) (b t) *ᵥ f (-t)

/-- The character involution acts on channel fibers without reversing frequency. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.channelCharacter
def channelCharacter (f : ℝ → Fin 2 → ℂ) : ℝ → Fin 2 → ℂ :=
  fun t => characterInvolution *ᵥ f t

-- Review role: BRIDGE | ArithmeticCharacterChannels.channelCharacter_involutive
theorem channelCharacter_involutive (f : ℝ → Fin 2 → ℂ) :
    channelCharacter (channelCharacter f) = f := by
  funext t
  simp only [channelCharacter, Matrix.mulVec_mulVec, characterInvolution_square,
    Matrix.one_mulVec]

-- Review role: BRIDGE | ArithmeticCharacterChannels.channelReflection_involutive
theorem channelReflection_involutive (a b : ℝ → ℂ)
    (ha : ∀ t, a t * a (-t) = 1) (hb : ∀ t, b t * b (-t) = 1)
    (f : ℝ → Fin 2 → ℂ) : channelReflection a b (channelReflection a b f) = f := by
  funext t
  simp only [channelReflection, neg_neg, Matrix.mulVec_mulVec,
    channelMatrix_reversal a b ha hb, Matrix.one_mulVec]

-- Review role: BRIDGE | ArithmeticCharacterChannels.channelReflection_commutes_character
theorem channelReflection_commutes_character (a b : ℝ → ℂ)
    (f : ℝ → Fin 2 → ℂ) :
    channelReflection a b (channelCharacter f) =
      channelCharacter (channelReflection a b f) := by
  funext t
  simp only [channelReflection, channelCharacter, Matrix.mulVec_mulVec,
    channelMatrix_commutes_character]

/-- Reading the first coordinate really isolates its coefficient in the new model. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.channelReflection_even_readout
theorem channelReflection_even_readout (a b : ℝ → ℂ)
    (f : ℝ → Fin 2 → ℂ) (t : ℝ) :
    channelReflection a b f t 0 = a t * f (-t) 0 := by
  simp [channelReflection, channelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Reading the second coordinate isolates the other coefficient. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.channelReflection_odd_readout
theorem channelReflection_odd_readout (a b : ℝ → ℂ)
    (f : ℝ → Fin 2 → ℂ) (t : ℝ) :
    channelReflection a b f t 1 = b t * f (-t) 1 := by
  simp [channelReflection, channelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Multiplication by a scalar spectral coefficient on arbitrary functions. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.phaseMultiply
def phaseMultiply (a f : ℝ → ℂ) : ℝ → ℂ := fun t => a t * f t

/-- A scalar coefficient followed by reversal of the spectral variable. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.phaseReflection
def phaseReflection (a f : ℝ → ℂ) : ℝ → ℂ := fun t => a t * f (-t)

/-- Two reflections compose to multiplication, with the second coefficient reflected. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.reflection_product
theorem reflection_product (a b f : ℝ → ℂ) :
    phaseReflection a (phaseReflection b f) =
      phaseMultiply (fun t => a t * b (-t)) f := by
  funext t
  simp [phaseReflection, phaseMultiply, mul_assoc]

-- Review role: BRIDGE | ArithmeticCharacterChannels.reflection_involutive
theorem reflection_involutive (a : ℝ → ℂ)
    (ha : ∀ t, a t * a (-t) = 1) (f : ℝ → ℂ) :
    phaseReflection a (phaseReflection a f) = f := by
  rw [reflection_product]
  funext t
  simp [phaseMultiply, ha t]

/-- A product coefficient is obtained by three reflections, including a
specified unweighted reversal, rather than by composing just two reflections. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.product_coefficient_reflection
theorem product_coefficient_reflection (a b f : ℝ → ℂ) :
    phaseReflection (fun t => a t * b t) f =
      phaseReflection a (phaseReflection (fun _ => 1) (phaseReflection b f)) := by
  funext t
  simp [phaseReflection, mul_assoc]

/-- The scalar reflection on the fiberwise determinant line of the new channels. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.determinantReflection
def determinantReflection (a b f : ℝ → ℂ) : ℝ → ℂ :=
  phaseReflection (fun t => (channelMatrix (a t) (b t)).det) f

-- Review role: BRIDGE | ArithmeticCharacterChannels.determinantReflection_formula
theorem determinantReflection_formula (a b f : ℝ → ℂ) :
    determinantReflection a b f = phaseReflection (fun t => a t * b t) f := by
  simp [determinantReflection, channelMatrix_det]

/-- An independently supplied scalar factorization has an exact determinant-line
interpretation. It does not produce a channel projection on its scalar source. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.corrected_determinant_reflection
theorem corrected_determinant_reflection (g d a b : ℝ → ℂ)
    (h : ∀ t, g t = d t * a t * b t) (f : ℝ → ℂ) :
    phaseReflection g f = phaseMultiply d (determinantReflection a b f) := by
  funext t
  simp [phaseReflection, phaseMultiply, determinantReflection, channelMatrix_det, h t,
    mul_assoc]

/-- Comparing a factorized return with one channel leaves the other channel as
a relative spectral multiplier. This is not itself a channel projection. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.relative_reflection
theorem relative_reflection (g d a b : ℝ → ℂ)
    (h : ∀ t, g t = d t * a t * b t) (ha : ∀ t, a t * a (-t) = 1)
    (f : ℝ → ℂ) :
    phaseReflection g (phaseReflection a f) = phaseMultiply (fun t => d t * b t) f := by
  funext t
  simp only [phaseReflection, phaseMultiply, neg_neg, h t]
  calc
    d t * a t * b t * (a (-t) * f t) =
        (d t * b t) * (a t * a (-t)) * f t := by ring
    _ = d t * b t * f t := by rw [ha t]; ring

/-- A common change of spectral gauge changes the reflection coefficient.
This is purely algebraic; invertibility is needed to call the operation a conjugation. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.reflection_gauge
theorem reflection_gauge (q a f : ℝ → ℂ) :
    phaseMultiply q (phaseReflection a (phaseMultiply (fun t => (q t)⁻¹) f)) =
      phaseReflection (fun t => q t * a t * (q (-t))⁻¹) f := by
  funext t
  simp [phaseMultiply, phaseReflection, mul_assoc]

/-- The coefficient of the even real-place completion, in the fixed Mellin gauge. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.evenCompletionCoefficient
def evenCompletionCoefficient (t : ℝ) : ℂ :=
  reflectionRatio Complex.Gammaℝ (criticalLine t)

/-- The odd coefficient retains the conductor-four factor. -/
-- Review role: SUPPORT | ArithmeticCharacterChannels.oddCompletionCoefficient
def oddCompletionCoefficient (t : ℝ) : ℂ :=
  reflectionRatio oddConductorFourFactor (criticalLine t)

-- Review role: BRIDGE | ArithmeticCharacterChannels.evenCompletionCoefficient_reversal
theorem evenCompletionCoefficient_reversal (t : ℝ) :
    evenCompletionCoefficient t * evenCompletionCoefficient (-t) = 1 :=
  critical_reflectionRatio_reversal Complex.Gammaℝ t gammaR_critical_ne_zero

-- Review role: BRIDGE | ArithmeticCharacterChannels.oddCompletionCoefficient_reversal
theorem oddCompletionCoefficient_reversal (t : ℝ) :
    oddCompletionCoefficient t * oddCompletionCoefficient (-t) = 1 :=
  critical_reflectionRatio_reversal oddConductorFourFactor t odd_critical_ne_zero

/-- The supplied even and odd completion coefficients give an unconditional
involution of the new vector-valued function space. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.completionReflection_involutive
theorem completionReflection_involutive (f : ℝ → Fin 2 → ℂ) :
    channelReflection evenCompletionCoefficient oddCompletionCoefficient
      (channelReflection evenCompletionCoefficient oddCompletionCoefficient f) = f :=
  channelReflection_involutive _ _ evenCompletionCoefficient_reversal
    oddCompletionCoefficient_reversal f

/-- The finite channel determinant is exactly the previously proved Gaussian
completion ratio; no factorization hypothesis is introduced here. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.completionChannels_det
theorem completionChannels_det (s : ℂ) :
    (channelMatrix (reflectionRatio Complex.Gammaℝ s)
      (reflectionRatio oddConductorFourFactor s)).det = reflectionRatio gaussianFactor s := by
  rw [channelMatrix_det, ← reflection_factorization]

/-- The determinant-line reflection of the actual completion coefficients. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.completionDeterminantReflection
theorem completionDeterminantReflection (f : ℝ → ℂ) :
    determinantReflection evenCompletionCoefficient oddCompletionCoefficient f =
      phaseReflection (fun t => reflectionRatio gaussianFactor (criticalLine t)) f := by
  unfold determinantReflection evenCompletionCoefficient oddCompletionCoefficient
  simp only [completionChannels_det]

/-- The rescaled degree-three reflection is the corrected determinant-line
reflection. The gamma factorization is proved in the imported module, not assumed. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.geometric_reflection_eq_corrected_determinant
theorem geometric_reflection_eq_corrected_determinant (f : ℝ → ℂ) :
    phaseReflection (fun t => gammaPhase (3 / 2) (2 * t)) f =
      phaseMultiply degreeThreeCorrection
        (determinantReflection evenCompletionCoefficient oddCompletionCoefficient f) := by
  apply corrected_determinant_reflection
  intro t
  simp only [evenCompletionCoefficient, oddCompletionCoefficient]
  rw [degree_three_eq_corrected_gaussian, reflection_factorization]
  ring

/-- The relative product of the rescaled geometric reflection and the even
completion reflection is precisely the corrected odd spectral multiplier. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.geometric_even_relative_reflection
theorem geometric_even_relative_reflection (f : ℝ → ℂ) :
    phaseReflection (fun t => gammaPhase (3 / 2) (2 * t))
      (phaseReflection evenCompletionCoefficient f) =
        phaseMultiply (fun t => degreeThreeCorrection t * oddCompletionCoefficient t) f := by
  apply relative_reflection _ _ _ _ _ evenCompletionCoefficient_reversal
  intro t
  simp only [evenCompletionCoefficient, oddCompletionCoefficient]
  rw [degree_three_eq_corrected_gaussian, reflection_factorization]
  ring

/-- A scalar flow on both channel fibers has twice the exponent on their
determinant line. This is a finite identity, not an assertion about a tensor
product of infinite-dimensional Hilbert spaces. -/
-- Review role: BRIDGE | ArithmeticCharacterChannels.diagonalFlow_det
theorem diagonalFlow_det (z : ℂ) :
    (channelMatrix (Complex.exp z) (Complex.exp z)).det = Complex.exp (2 * z) := by
  rw [channelMatrix_det, ← Complex.exp_add]
  congr 1
  ring

end Drk.FPL.ArithmeticCharacterChannels
