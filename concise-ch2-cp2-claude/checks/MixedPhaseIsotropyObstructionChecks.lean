-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.MixedPhaseIsotropyObstruction

/-! The finite phase obstruction uses the same root twice and a supplied
scalar jet. Controls distinguish it from an exclusion of arbitrary conjugate
transport or metric-preserving quaternionic/octonionic symmetries. -/

noncomputable section
open Drk.FPL Drk.FPL.MixedPhaseIsotropyObstruction
open QuaternionicBoundaryObstruction QuaternionicGeneratorContraction
open scoped Quaternion

-- One quaternionic coordinate is sufficient for the calculated pair.
example :
    QuaternionicInverterSquare.inverterRoot 1
      (QuaternionicInverterSquare.inverterRoot 1 (quaternionicReal (0 : Fin 1))) =
        quaternionicReal 0 ∧
    QuaternionicInverterSquare.inverterRoot 1
      (QuaternionicInverterSquare.inverterRoot 1 (quaternionicImaginary (0 : Fin 1))) =
        -quaternionicImaginary 0 := quaternionic_square_pair 0

-- This is the existing product-preserving Fano root, not an S7 group action.
example :
    OctonionicInverterSquare.inverterRoot
      (OctonionicInverterSquare.inverterRoot octonionicReal) = octonionicReal ∧
    OctonionicInverterSquare.inverterRoot
      (OctonionicInverterSquare.inverterRoot octonionicImaginary) =
        -octonionicImaginary := octonionic_square_pair

-- Zero phase is consistent; the nonzero response hypothesis is essential.
example :
    (∀ x y : Horizontal 1,
      (fun _ _ : Horizontal 1 => (0 : ℂ)) (QuaternionicInverterSquare.inverterRoot 1 x)
        (QuaternionicInverterSquare.inverterRoot 1 y) =
          (fun _ _ : Horizontal 1 => (0 : ℂ)) x y) ∧
    (fun _ _ : Horizontal 1 => (0 : ℂ)) (quaternionicReal 0) (quaternionicImaginary 0) = 0 := by
  simp

-- Conjugation on a complex chart really transports a nonzero scalar phase.
-- Its square fixes i, so the square-negates-direction premise is absent.
example :
    (∀ z w : ℂ, star z * star (star w) = star (z * star w)) ∧
    ((1 : ℂ) * star Complex.I).im ≠ 0 ∧
    star (star Complex.I) = Complex.I := by
  constructor
  · intro z w
    simp [star_mul, mul_comm]
  constructor <;> simp

/-- The selected complex component of the full quaternionic mixed pairing. -/
-- Review role: DIAGNOSTIC | MixedPhaseIsotropyObstructionChecks.selectedPhase
private def selectedPhase (x y : Horizontal 1) : ℂ :=
  ⟨(x 0 * star (y 0)).re, (x 0 * star (y 0)).imI⟩

-- This phase is nonzero on (1,i), but the actual root sends i to -k.
-- Neither ordinary nor conjugating covariance holds for the selected readout.
example :
    selectedPhase (quaternionicReal 0) (quaternionicImaginary 0) = -Complex.I ∧
    selectedPhase (QuaternionicInverterSquare.inverterRoot 1 (quaternionicReal 0))
      (QuaternionicInverterSquare.inverterRoot 1 (quaternionicImaginary 0)) = 0 ∧
    ¬ ((∀ x y, selectedPhase (QuaternionicInverterSquare.inverterRoot 1 x)
        (QuaternionicInverterSquare.inverterRoot 1 y) = selectedPhase x y) ∨
      (∀ x y, selectedPhase (QuaternionicInverterSquare.inverterRoot 1 x)
        (QuaternionicInverterSquare.inverterRoot 1 y) = star (selectedPhase x y))) := by
  have hval : selectedPhase (quaternionicReal 0) (quaternionicImaginary 0) = -Complex.I := by
    apply Complex.ext <;> norm_num [selectedPhase, quaternionicReal, quaternionicImaginary, iUnit]
  have hroot : selectedPhase
      (QuaternionicInverterSquare.inverterRoot 1 (quaternionicReal 0))
      (QuaternionicInverterSquare.inverterRoot 1 (quaternionicImaginary 0)) = 0 := by
    change (⟨(conjugation unitJ ((quaternionicReal 0) 0) *
      star (conjugation unitJ ((quaternionicImaginary 0) 0))).re,
      (conjugation unitJ ((quaternionicReal 0) 0) *
      star (conjugation unitJ ((quaternionicImaginary 0) 0))).imI⟩ : ℂ) = 0
    rw [QuaternionicInverterSquare.root_coordinates, QuaternionicInverterSquare.root_coordinates]
    apply Complex.ext <;> norm_num [quaternionicReal, quaternionicImaginary, iUnit]
  refine ⟨hval, hroot, ?_⟩
  intro h
  rcases h with h | h
  · have hpair := h (quaternionicReal 0) (quaternionicImaginary 0)
    rw [hroot, hval] at hpair
    norm_num [Complex.ext_iff] at hpair
  · have hpair := h (quaternionicReal 0) (quaternionicImaginary 0)
    rw [hroot, hval] at hpair
    norm_num [Complex.ext_iff] at hpair

-- A constant nonzero phase transports ordinarily, but violates the required
-- negative-direction law. Thus covariance and nonzero phase alone do not contradict.
example :
    (∀ x y : Horizontal 1,
      (fun _ _ : Horizontal 1 => Complex.I) (QuaternionicInverterSquare.inverterRoot 1 x)
        (QuaternionicInverterSquare.inverterRoot 1 y) =
          (fun _ _ : Horizontal 1 => Complex.I) x y) ∧
    Complex.I.im ≠ 0 ∧
    (fun _ _ : Horizontal 1 => Complex.I) (quaternionicReal 0) (-quaternionicImaginary 0) ≠
      -(fun _ _ : Horizontal 1 => Complex.I) (quaternionicReal 0) (quaternionicImaginary 0) := by
  norm_num [Complex.ext_iff]

-- The O endpoint has the identical scalar obligations and its own genuine root.
example
    (T : OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal → ℂ)
    (hc : (∀ x y, T (OctonionicInverterSquare.inverterRoot x)
        (OctonionicInverterSquare.inverterRoot y) = T x y) ∨
      (∀ x y, T (OctonionicInverterSquare.inverterRoot x)
        (OctonionicInverterSquare.inverterRoot y) = star (T x y)))
    (hn : T octonionicReal (-octonionicImaginary) = -T octonionicReal octonionicImaginary)
    (hv : (T octonionicReal octonionicImaginary).im ≠ 0) : False :=
  octonionic_nonzero_phase_excluded T hc hn hv

#print axioms square_preserves
#print axioms value_zero_of_fixed_negated
#print axioms bilinear_value_zero
#print axioms quaternionic_square_pair
#print axioms quaternionic_nonzero_phase_excluded
#print axioms octonionic_square_pair
#print axioms octonionic_nonzero_phase_excluded
