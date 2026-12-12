import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
The determinant line of the projective tangent in arbitrary finite complex
dimension, computed in a block chart. A line is represented by ℂ, its quotient
complement by n → ℂ, and the intrinsic tangent by Homℂ(ℂ, n → ℂ). The induced
Hom action is calculated before choosing its evaluation-at-one coordinates.

Carrier determinant one does not assert tangent determinant one. The positive
and negative determinant-line characters are inverse. These are geometric
representation calculations; identifying their nonzero representative with the
maintained DRK object remains a separate construction calculation. No global
identification of compact and noncompact manifolds or section spaces is made.
-/

noncomputable section
namespace Drk.FPL.IntrinsicDeterminantLine

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The carrier action on quotient complement plus distinguished line. -/
-- Review role: SUPPORT | IntrinsicDeterminantLine.carrier
def carrier (A : Matrix n n ℂ) (lam : ℂ) : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks A 0 0 (lam • (1 : Matrix (Fin 1) (Fin 1) ℂ))

/-- Coordinates of the tangent action on L* ⊗ (V/L). -/
-- Review role: SUPPORT | IntrinsicDeterminantLine.tangent
def tangent (A : Matrix n n ℂ) (lam : ℂ) : Matrix n n ℂ := lam⁻¹ • A

/-- The actual induced Hom action: postcompose by A, precompose by the inverse
line action. A nonzero lam is supplied by carrier determinant one below. -/
-- Review role: SUPPORT | IntrinsicDeterminantLine.homAction
def homAction (A : Matrix n n ℂ) (lam : ℂ) (f : ℂ →ₗ[ℂ] (n → ℂ)) :
    ℂ →ₗ[ℂ] (n → ℂ) :=
  A.mulVecLin.comp (f.comp (lam⁻¹ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)))

/-- Evaluation at a chosen unit representative of L gives tangent coordinates. -/
-- Review role: SUPPORT | IntrinsicDeterminantLine.homCoordinates
def homCoordinates : (ℂ →ₗ[ℂ] (n → ℂ)) ≃ₗ[ℂ] (n → ℂ) :=
  LinearMap.ringLmapEquivSelf ℂ ℂ (n → ℂ)

omit [DecidableEq n] in
/-- The L* factor is computed from the induced Hom action, not omitted. -/
-- Review role: BRIDGE | IntrinsicDeterminantLine.homAction_eval_one
theorem homAction_eval_one (A : Matrix n n ℂ) (lam : ℂ) (f : ℂ →ₗ[ℂ] (n → ℂ)) :
    homCoordinates (homAction A lam f) = (tangent A lam).mulVec (homCoordinates f) := by
  change A.mulVecLin (f ((lam⁻¹ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1)) =
    (lam⁻¹ • A).mulVec (f 1)
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, Matrix.smul_mulVec]
  rfl

-- Review role: SUPPORT | IntrinsicDeterminantLine.carrier_det
theorem carrier_det (A : Matrix n n ℂ) (lam : ℂ) : (carrier A lam).det = A.det * lam := by
  simp [carrier, Matrix.det_fromBlocks_zero₂₁]

/-- The scalar action on the tangent determinant line. -/
-- Review role: SUPPORT | IntrinsicDeterminantLine.character
def character (A : Matrix n n ℂ) (lam : ℂ) : ℂ := (tangent A lam).det

-- Review role: SUPPORT | IntrinsicDeterminantLine.character_formula
theorem character_formula (A : Matrix n n ℂ) (lam : ℂ) :
    character A lam = (lam⁻¹) ^ Fintype.card n * A.det :=
  Matrix.det_smul A lam⁻¹

/-- No separate nonzero line-factor hypothesis is needed for this carrier. -/
-- Review role: BRIDGE | IntrinsicDeterminantLine.line_ne_zero_of_carrier_det_one
theorem line_ne_zero_of_carrier_det_one (A : Matrix n n ℂ) (lam : ℂ)
    (hdet : (carrier A lam).det = 1) : lam ≠ 0 := by
  intro hzero
  rw [carrier_det, hzero, mul_zero] at hdet
  exact zero_ne_one hdet

-- Review role: BRIDGE | IntrinsicDeterminantLine.line_inverse_eq_det
theorem line_inverse_eq_det (A : Matrix n n ℂ) (lam : ℂ)
    (hdet : (carrier A lam).det = 1) : lam⁻¹ = A.det := by
  have hlam := line_ne_zero_of_carrier_det_one A lam hdet
  rw [carrier_det] at hdet
  calc
    lam⁻¹ = (A.det * lam) * lam⁻¹ := by rw [hdet, one_mul]
    _ = A.det := by rw [mul_assoc, mul_inv_cancel₀ hlam, mul_one]

/-- Carrier volume preservation leaves the projective line character with
weight n+1; it does not by itself set this character to one. -/
-- Review role: BRIDGE | IntrinsicDeterminantLine.character_of_carrier_det_one
theorem character_of_carrier_det_one (A : Matrix n n ℂ) (lam : ℂ)
    (hdet : (carrier A lam).det = 1) :
    character A lam = (lam⁻¹) ^ (Fintype.card n + 1) := by
  rw [character_formula, ← line_inverse_eq_det A lam hdet, pow_succ]

-- Review role: BRIDGE | IntrinsicDeterminantLine.character_eq_det_power
theorem character_eq_det_power (A : Matrix n n ℂ) (lam : ℂ)
    (hdet : (carrier A lam).det = 1) :
    character A lam = A.det ^ (Fintype.card n + 1) := by
  rw [character_of_carrier_det_one A lam hdet, line_inverse_eq_det A lam hdet]

/-- The top alternating volume of a frame, written on its columns. -/
-- Review role: SUPPORT | IntrinsicDeterminantLine.topVolume
def topVolume : (n → ℂ) [⋀^n]→ₗ[ℂ] ℂ := Matrix.detRowAlternating

-- Review role: SUPPORT | IntrinsicDeterminantLine.topVolume_columns
theorem topVolume_columns (X : Matrix n n ℂ) : topVolume X.transpose = X.det :=
  Matrix.det_transpose X

/-- The full alternating-volume return of the induced tangent action. -/
-- Review role: BRIDGE | IntrinsicDeterminantLine.volume_return
theorem volume_return (A : Matrix n n ℂ) (lam : ℂ) (X : Matrix n n ℂ) :
    (tangent A lam * X).det = character A lam * X.det := Matrix.det_mul _ _

/-- Exact return of a nonzero determinant representative fixes its character,
without a scalar normalization or a new determinant-one premise. -/
-- Review role: BRIDGE | IntrinsicDeterminantLine.exact_volume_return_iff
theorem exact_volume_return_iff (A : Matrix n n ℂ) (lam : ℂ) (X : Matrix n n ℂ)
    (hX : X.det ≠ 0) :
    (tangent A lam * X).det = X.det ↔ character A lam = 1 := by
  rw [volume_return]
  constructor
  · intro h
    apply mul_right_cancel₀ hX
    simpa only [one_mul] using h
  · intro h
    rw [h, one_mul]

/-- Compact tangent determinant versus noncompact cotangent determinant. -/
-- Review role: SUPPORT | IntrinsicDeterminantLine.signedCharacter
def signedCharacter (compact : Bool) (A : Matrix n n ℂ) (lam : ℂ) : ℂ :=
  if compact then character A lam else (character A lam)⁻¹

/-- The opposite determinant-line characters cancel under the same stabilizer;
this cancellation is valid in every dimension. -/
-- Review role: BRIDGE | IntrinsicDeterminantLine.signed_pair_cancel
theorem signed_pair_cancel (A : Matrix n n ℂ) (lam : ℂ)
    (hdet : (carrier A lam).det = 1) :
    signedCharacter true A lam * signedCharacter false A lam = 1 := by
  have hχ : character A lam ≠ 0 := by
    rw [character_of_carrier_det_one A lam hdet]
    exact pow_ne_zero _ (inv_ne_zero (line_ne_zero_of_carrier_det_one A lam hdet))
  exact mul_inv_cancel₀ hχ

/-- Exact return of either signed nonzero representative imposes the same
character-one condition; pairing the two representatives does not impose it. -/
-- Review role: BRIDGE | IntrinsicDeterminantLine.exact_signed_return_iff
theorem exact_signed_return_iff (compact : Bool) (A : Matrix n n ℂ) (lam Ω : ℂ)
    (hΩ : Ω ≠ 0) : signedCharacter compact A lam * Ω = Ω ↔ character A lam = 1 := by
  have hc : signedCharacter compact A lam * Ω = Ω ↔ signedCharacter compact A lam = 1 := by
    constructor
    · intro h
      apply mul_right_cancel₀ hΩ
      simpa only [one_mul] using h
    · intro h
      rw [h, one_mul]
  rw [hc]
  cases compact <;> simp [signedCharacter]

end Drk.FPL.IntrinsicDeterminantLine
