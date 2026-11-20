import Drk.Papers.NoFreeParameters.ActualPhaseCharacter
import Drk.Papers.NoFreeParameters.QuaternionicPhaseCharacter

/-!
The actual anchor-fixing complex input circle has a geometric embedding into
the quaternionic two-coordinate carrier. Unit quaternions act on the second
coordinate, preserving the full quaternion-valued Hermitian Gram form and
fixing the first coordinate anchor. Restriction to complex coordinates is
exactly ActualPhaseCharacter.axisEmbedding, not the different balanced circle.

Conjugation by j inverts its quarter phase, but also moves the chosen complex
slice. These are calculated carrier actions, not a claimed quaternionic DRK
realization or preservation of a scalar produced-content decoder. The latter
would still need to be derived from the same reproductive construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicPhaseEmbedding

open Quaternion QuaternionicGeneratorContraction QuaternionicPhaseCharacter

local notation "ℍ" => Quaternion ℝ

/-- The quaternionic carrier has two quaternion coordinates. -/
-- Review role: SUPPORT | QuaternionicPhaseEmbedding.Vec
abbrev Vec := Fin 2 → ℍ

/-- The action is the literal diagonal quaternion matrix diag(1,q). -/
-- Review role: SUPPORT | QuaternionicPhaseEmbedding.anchorTransport
def anchorTransport (q : PhaseGroup) (x : Vec) : Vec := ![x 0, (q : ℍ) * x 1]

/-- No real part or norm is taken in this Hermitian pairing. -/
-- Review role: SUPPORT | QuaternionicPhaseEmbedding.gram
def gram (x y : Vec) : ℍ := star (x 0) * y 0 + star (x 1) * y 1

/-- Identity transport is calculated on both coordinates. -/
-- Review role: BRIDGE | QuaternionicPhaseEmbedding.anchorTransport_one
theorem anchorTransport_one (x : Vec) : anchorTransport 1 x = x := by
  funext a
  fin_cases a <;> simp [anchorTransport]

/-- The same coordinate action obeys the quaternionic group composition law. -/
-- Review role: BRIDGE | QuaternionicPhaseEmbedding.anchorTransport_mul
theorem anchorTransport_mul (q r : PhaseGroup) (x : Vec) :
    anchorTransport (q * r) x = anchorTransport q (anchorTransport r x) := by
  funext a
  fin_cases a <;> simp [anchorTransport, mul_assoc]

/-- Inverse transport is supplied by the inverse unit quaternion. -/
-- Review role: BRIDGE | QuaternionicPhaseEmbedding.anchorTransport_inverse
theorem anchorTransport_inverse (q : PhaseGroup) (x : Vec) :
    anchorTransport q⁻¹ (anchorTransport q x) = x := by
  rw [← anchorTransport_mul, inv_mul_cancel, anchorTransport_one]

/-- The entering coordinate anchor is fixed for every unit quaternion. -/
-- Review role: MAIN | QuaternionicPhaseEmbedding.anchor_fixed
theorem anchor_fixed (q : PhaseGroup) :
    anchorTransport q (![1, 0] : Vec) = ![1, 0] := by
  funext a
  fin_cases a <;> simp [anchorTransport]

/-- Full quaternion-valued Gram preservation, before any scalar projection. -/
-- Review role: MAIN | QuaternionicPhaseEmbedding.gram_preserved
theorem gram_preserved (q : PhaseGroup) (x y : Vec) :
    gram (anchorTransport q x) (anchorTransport q y) = gram x y := by
  simp only [gram, anchorTransport, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, star_mul]
  have hq : star (q : ℍ) * (q : ℍ) = 1 := q.property.1
  rw [mul_assoc, ← mul_assoc (star (q : ℍ)) (q : ℍ), hq, one_mul]

/-- The selected complex slice as an explicit real-coordinate ring map. -/
-- Review role: SUPPORT | QuaternionicPhaseEmbedding.complexScalar
def complexScalar : ℂ →+* ℍ where
  toFun z := ⟨z.re, z.im, 0, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' z w := by apply Quaternion.ext <;> simp
  map_mul' z w := by apply Quaternion.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The standard complex slice of each quaternion coordinate. -/
-- Review role: SUPPORT | QuaternionicPhaseEmbedding.complexVector
def complexVector (z : Fin 2 → ℂ) : Vec := fun a => complexScalar (z a)

/-- Complex conjugation is the restriction of quaternionic star. -/
-- Review role: BRIDGE | QuaternionicPhaseEmbedding.ofComplex_star
theorem ofComplex_star (z : ℂ) :
    complexScalar (star z) = star (complexScalar z) := by
  apply Quaternion.ext <;> simp [complexScalar]

/-- The complex unit circle embeds into the actual unit quaternion group. -/
-- Review role: SUPPORT | QuaternionicPhaseEmbedding.circleEmbedding
def circleEmbedding : unitary ℂ →* PhaseGroup where
  toFun ζ := ⟨complexScalar (ζ : ℂ), by
    constructor
    · change star (complexScalar (ζ : ℂ)) * complexScalar (ζ : ℂ) = 1
      rw [← ofComplex_star, ← map_mul, ζ.property.1, map_one]
    · change complexScalar (ζ : ℂ) * star (complexScalar (ζ : ℂ)) = 1
      rw [← ofComplex_star, ← map_mul, ζ.property.2, map_one]⟩
  map_one' := by apply Subtype.ext; exact map_one complexScalar
  map_mul' ζ η := by apply Subtype.ext; exact map_mul complexScalar _ _

/-- The quaternionic action restricts to the actual unbalanced input circle. -/
-- Review role: MAIN | QuaternionicPhaseEmbedding.actual_axis_intertwining
theorem actual_axis_intertwining (ζ : unitary ℂ) (z : Fin 2 → ℂ) :
    anchorTransport (circleEmbedding ζ) (complexVector z) =
      complexVector ((ActualPhaseCharacter.axisEmbedding ζ : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) := by
  funext a
  fin_cases a <;>
    simp [anchorTransport, circleEmbedding, complexVector,
      ActualPhaseCharacter.axisEmbedding, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Quaternionic Hermitian pairing restricts to the complex Hermitian pairing. -/
-- Review role: MAIN | QuaternionicPhaseEmbedding.gram_complexVector
theorem gram_complexVector (z w : Fin 2 → ℂ) :
    gram (complexVector z) (complexVector w) =
      complexScalar (star (z 0) * w 0 + star (z 1) * w 1) := by
  simp only [gram, complexVector, map_add, map_mul, ofComplex_star]

/-- The quarter phase of the embedded input circle is the actual quaternion i. -/
-- Review role: MAIN | QuaternionicPhaseEmbedding.circleEmbedding_quarter
theorem circleEmbedding_quarter (ζ : unitary ℂ) (hζ : (ζ : ℂ) = Complex.I) :
    circleEmbedding ζ = iPhase := by
  apply Subtype.ext
  change complexScalar (ζ : ℂ) = iUnit
  rw [hζ]
  apply Quaternion.ext <;> simp [complexScalar, iUnit]

/-- The weight-one quarter phase in the existing complex input circle. -/
-- Review role: SUPPORT | QuaternionicPhaseEmbedding.iCircle
def iCircle : unitary ℂ := ⟨Complex.I, by
  constructor <;> norm_num [Complex.star_def]⟩

-- Review role: BRIDGE | QuaternionicPhaseEmbedding.iCircle_coe
theorem iCircle_coe : (iCircle : ℂ) = Complex.I := rfl

-- Review role: MAIN | QuaternionicPhaseEmbedding.circleEmbedding_i
theorem circleEmbedding_i : circleEmbedding iCircle = iPhase :=
  circleEmbedding_quarter iCircle rfl

/-- Within the same anchor-fixing quaternionic action j conjugates the
quarter input phase to its inverse. -/
-- Review role: MAIN | QuaternionicPhaseEmbedding.j_conjugates_quarter_action
theorem j_conjugates_quarter_action (x : Vec) :
    anchorTransport jPhase (anchorTransport iPhase (anchorTransport jPhase⁻¹ x)) =
      anchorTransport iPhase⁻¹ x := by
  rw [← anchorTransport_mul, ← anchorTransport_mul,
    j_conjugates_i_to_inverse]

/-- The same j-transport moves a complex slice vector outside that slice. -/
-- Review role: MAIN | QuaternionicPhaseEmbedding.j_moves_complex_slice
theorem j_moves_complex_slice :
    ¬ ∃ z : Fin 2 → ℂ,
      anchorTransport jPhase (complexVector (![0, 1] : Fin 2 → ℂ)) = complexVector z := by
  rintro ⟨z, hz⟩
  have h := congrArg (fun x : Vec => (x 1).imJ) hz
  norm_num [anchorTransport, complexVector, jPhase, jUnit,
    complexScalar] at h

end Drk.FPL.QuaternionicPhaseEmbedding
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
