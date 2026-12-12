import Drk.Papers.NoFreeParameters.ActualRelativePhaseGenerator
import Drk.Papers.NoFreeParameters.ActualPresentationNaturality
import Mathlib.Algebra.Star.Unitary

/-!
The weight-one phase of the actual complex CH2/CP2 candidate extends to the
character det on its full complex unitary INPUT-transport group. The embedded
circle diag(1,zeta) fixes the coordinate anchor and every indexed axial section,
while multiplying the carried frame phase by zeta. Its action on that complete
packet is exactly the already admitted phase variation.

This input transport is distinct from the regenerated RELATIVE RETURN. The
latter has determinant one and opposite weights on the entering and produced
anchors. The equality of their output weights below does not identify their
determinants. No extension to quaternionic transports is asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualPhaseCharacter

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ActualPresentationNaturality ActualRelativePhaseGenerator ProducedBoundaryResponse

/-- All complex unitary coordinate transports of the implemented carrier. -/
-- Review role: SUPPORT | ActualPhaseCharacter.TransportGroup
abbrev TransportGroup := unitary (Matrix (Fin 2) (Fin 2) ℂ)

/-- The actual carried-frame phase multiplier on the full input group. -/
-- Review role: SUPPORT | ActualPhaseCharacter.character
def character : TransportGroup →* ℂ where
  toFun U := (U : Matrix (Fin 2) (Fin 2) ℂ).det
  map_one' := Matrix.det_one
  map_mul' U V := Matrix.det_mul (U : Matrix (Fin 2) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ)

/-- The anchor-fixing unit circle, including its group multiplication. -/
-- Review role: SUPPORT | ActualPhaseCharacter.axisEmbedding
def axisEmbedding : unitary ℂ →* TransportGroup where
  toFun ζ := ⟨!![1, 0; 0, (ζ : ℂ)], by
    change (star (!![1, 0; 0, (ζ : ℂ)])) * !![1, 0; 0, (ζ : ℂ)] = 1 ∧
      !![1, 0; 0, (ζ : ℂ)] * star (!![1, 0; 0, (ζ : ℂ)]) = 1
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · exact ζ.property.1
    · exact ζ.property.2⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' ζ η := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Restriction of the full character is the faithful weight-one circle. -/
-- Review role: MAIN | ActualPhaseCharacter.character_axisEmbedding
theorem character_axisEmbedding (ζ : unitary ℂ) :
    character (axisEmbedding ζ) = (ζ : ℂ) := by
  simp [character, axisEmbedding, Matrix.det_fin_two]

/-- The opposite-weight circle has determinant one; it is a different matrix
from the anchor-fixing input circle. No quaternionic extension is defined here. -/
-- Review role: SUPPORT | ActualPhaseCharacter.balancedCircle
def balancedCircle (ζ : unitary ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star (ζ : ℂ), 0; 0, (ζ : ℂ)]

/-- Opposite circle weights cancel in the full determinant character. -/
-- Review role: MAIN | ActualPhaseCharacter.balancedCircle_det
theorem balancedCircle_det (ζ : unitary ℂ) : (balancedCircle ζ).det = 1 := by
  simpa [balancedCircle, Matrix.det_fin_two] using ζ.property.1

/-- A nontrivial input phase path cannot be identified with the balanced
relative-return circle: their determinants already distinguish them. -/
-- Review role: MAIN | ActualPhaseCharacter.axis_ne_balancedCircle
theorem axis_ne_balancedCircle (ζ : unitary ℂ) (hζ : ζ ≠ 1) :
    (axisEmbedding ζ : Matrix (Fin 2) (Fin 2) ℂ) ≠ balancedCircle ζ := by
  intro h
  have hd := congrArg Matrix.det h
  change character (axisEmbedding ζ) = (balancedCircle ζ).det at hd
  rw [character_axisEmbedding, balancedCircle_det] at hd
  exact hζ (Subtype.ext hd)

/-- Read the same frame multiplier from the fully transported state. -/
-- Review role: BRIDGE | ActualPhaseCharacter.transported_phase
theorem transported_phase {compact : Bool} {Index : Type*}
    (U : TransportGroup) (s : State compact Index) :
    (transportState compact Index U s).phase = character U * s.phase := rfl

/-- Every indexed axial section is preserved; only the carried frame phase changes. -/
-- Review role: MAIN | ActualPhaseCharacter.axis_transport
theorem axis_transport (compact : Bool) (Index : Type*) (ζ : unitary ℂ)
    (δ : ℂ) (r : Index → ℂ) :
    transportState compact Index (axisEmbedding ζ)
        (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r) =
      PhaseSectionCalculation.phaseAxisCandidate compact Index ((ζ : ℂ) * δ) r := by
  have hU : (axisEmbedding ζ : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (axisEmbedding ζ : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    (axisEmbedding ζ).property.1
  have ha : (axisEmbedding ζ : Matrix (Fin 2) (Fin 2) ℂ).mulVec
      (![1, 0] : Vec) = ![1, 0] := by
    ext i
    fin_cases i <;> simp [axisEmbedding, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simpa only [← character_axisEmbedding ζ] using
    phaseAxisCandidate_transport compact Index (axisEmbedding ζ) hU ha δ r

/-- The actual continuous phase parameter as an element of the unit circle. -/
-- Review role: SUPPORT | ActualPhaseCharacter.realPhase
def realPhase (t : ℝ) : unitary ℂ :=
  ⟨Complex.exp ((t : ℂ) * Complex.I), by
    have he : star (Complex.exp ((t : ℂ) * Complex.I)) =
        Complex.exp (-((t : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp
    constructor <;> rw [he, ← Complex.exp_add] <;> simp⟩

/-- Full input transport coincides with the admitted phase curve of the packet. -/
-- Review role: BRIDGE | ActualPhaseCharacter.axis_transport_eq_phaseCurve
theorem axis_transport_eq_phaseCurve (compact : Bool) (Index : Type*)
    (δ : ℂ) (r : Index → ℂ) (t : ℝ) :
    transportState compact Index (axisEmbedding (realPhase t))
        (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r) =
      phaseCurve compact Index
        (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r) t := by
  rw [axis_transport]
  rfl

/-- The full input character restricts to exactly the calculated phase weight. -/
-- Review role: BRIDGE | ActualPhaseCharacter.character_realPhase
theorem character_realPhase (t : ℝ) :
    character (axisEmbedding (realPhase t)) = Complex.exp ((t : ℂ) * Complex.I) :=
  character_axisEmbedding _

/-- Its first variation is nonzero; no new response witness is assumed. -/
-- Review role: MAIN | ActualPhaseCharacter.character_derivative
theorem character_derivative :
    HasDerivAt (fun t : ℝ => character (axisEmbedding (realPhase t))) Complex.I 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  simpa only [character_realPhase, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, one_mul] using (h.mul_const Complex.I).cexp

/-- The same phase weight is read on the actual regenerated produced anchor.
The group element inside character is the INPUT circle, not comparison. -/
-- Review role: MAIN | ActualPhaseCharacter.actual_comparison_output_weight
theorem actual_comparison_output_weight {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (t : ℝ) :
    (comparison s t).mulVec (producedAnchor s) =
      character (axisEmbedding (realPhase t)) • producedAnchor s := by
  rw [character_realPhase]
  exact comparison_on_output hs t

/-- Opposite entering/output weights keep the relative-return determinant one. -/
-- Review role: MAIN | ActualPhaseCharacter.comparison_det_one
theorem comparison_det_one {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (t : ℝ) :
    (comparison s t).det = 1 := by
  rw [comparison_eq_regenerated hs, Matrix.det_mul, Matrix.det_conjTranspose]
  have h0 := sharedReturn_det_one s.phase s.direction hs.2.1 hs.2.2
  have ht := sharedReturn_det_one (phaseCurve compact Index s t).phase
    (phaseCurve compact Index s t).direction
    (phase_curve_admitted compact Index hs t).2.1
    (phase_curve_admitted compact Index hs t).2.2
  change (sharedReturn (phaseCurve compact Index s t).phase
    (phaseCurve compact Index s t).direction).det *
    star (sharedReturn s.phase s.direction).det = 1
  rw [ht, h0, star_one, mul_one]

end Drk.FPL.ActualPhaseCharacter
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
