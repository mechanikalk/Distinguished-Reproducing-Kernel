import Drk.Papers.NoFreeParameters.QuaternionicPhaseEmbedding
import Drk.Papers.NoFreeParameters.ProducedPhaseCharacter

/-!
A calculated quaternion-valued extension of the produced phase decoder in
the entering coordinate-anchor chart. The implemented decoder is the negative
second coordinate of the label recovered from its actual produced section.
This formula extends to quaternion coordinates without an arbitrary scalar
projection, and transports by left multiplication by the same unit quaternion.

It does not stay in the chosen complex scalar line: j moves every nonzero
complex decoded value outside it. Projection back to the original real/i
coordinates instead kills that value. Conjugation by j has a different law,
complex conjugation. No quaternionic successor, reproduced integral, allowed
presentation family, or full-datum counterexample is asserted. The actual
produced-content identification is on the existing complex construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicProducedLineTransport

open Quaternion QuaternionicGeneratorContraction QuaternionicPhaseCharacter
open QuaternionicPhaseEmbedding ProducedPhaseReconstruction
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualBoundaryMarker
open ProducedPhaseCharacter

local notation "ℍ" => Quaternion ℝ

/-- Forget the j and k components; this projection is tested, not imposed
as a reproductive decoder. -/
-- Review role: SUPPORT | QuaternionicProducedLineTransport.scalarProjection
def scalarProjection (q : ℍ) : ℂ := ⟨q.re, q.imI⟩

-- Review role: BRIDGE | QuaternionicProducedLineTransport.scalarProjection_complexScalar
theorem scalarProjection_complexScalar (z : ℂ) :
    scalarProjection (complexScalar z) = z := by
  apply Complex.ext <;> rfl

-- Review role: BRIDGE | QuaternionicProducedLineTransport.complexScalar_injective
theorem complexScalar_injective : Function.Injective complexScalar := by
  intro z w h
  simpa only [scalarProjection_complexScalar] using congrArg scalarProjection h

-- Review role: BRIDGE | QuaternionicProducedLineTransport.complexScalar_nonzero
theorem complexScalar_nonzero {z : ℂ} (hz : z ≠ 0) : complexScalar z ≠ 0 := by
  intro h
  apply hz
  apply complexScalar_injective
  simpa using h

/-- The entering-anchor chart's signed cross-event readout. -/
-- Review role: SUPPORT | QuaternionicProducedLineTransport.axisReadout
def axisReadout (v : QuaternionicPhaseEmbedding.Vec) : ℍ := -(v 1)

/-- The extension exactly matches the existing spatial decoder on every
section, after decoding its label in the complex carrier. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.axisReadout_phaseFromProduced
theorem axisReadout_phaseFromProduced (r : ℂ) (f : Section) :
    axisReadout (complexVector (directionFromSection r f)) =
      complexScalar (phaseFromProduced (![1, 0] : GlobalReturnSuccessor.Vec) r f) := by
  simp [axisReadout, complexVector, phaseFromProduced, columns, Matrix.det_fin_two]

/-- This is the literal produced marker of the existing reproductive event,
not an independently supplied label. Other indexed content is retained. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.actual_marker_readout
theorem actual_marker_readout {compact : Bool} {Index : Type*}
    (s : State compact Index) (hanchor : s.direction = ![1, 0]) :
    axisReadout (complexVector (directionFromSection (1 / 2 : ℂ)
      (((gluedProposal compact (Option Index)).successor (enrich s)).content none : Section))) =
      complexScalar (decodedPhase s) := by
  rw [axisReadout_phaseFromProduced]
  simp only [decodedPhase, hanchor]

/-- Admission supplies the nonzero value of the same actual produced marker. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.actual_marker_nonzero
theorem actual_marker_nonzero {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hanchor : s.direction = ![1, 0]) :
    axisReadout (complexVector (directionFromSection (1 / 2 : ℂ)
      (((gluedProposal compact (Option Index)).successor (enrich s)).content none : Section))) ≠ 0 := by
  rw [actual_marker_readout s hanchor]
  exact complexScalar_nonzero (decodedPhase_nonzero hs)

/-- The complete quaternionic anchor action has a quaternion-valued readout
law. There is no projection to a chosen complex component. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.axisReadout_transport
theorem axisReadout_transport (q : PhaseGroup) (v : QuaternionicPhaseEmbedding.Vec) :
    axisReadout (anchorTransport q v) = (q : ℍ) * axisReadout v := by
  change -((q : ℍ) * v 1) = (q : ℍ) * -(v 1)
  exact (mul_neg _ _).symm

/-- Preserving the selected complex scalar line by left multiplication is
equivalent to the multiplying quaternion already belonging to that line. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.scalar_line_preserved_iff
theorem scalar_line_preserved_iff (q : ℍ) :
    (∀ z : ℂ, q * complexScalar z ∈ Set.range complexScalar) ↔
      q ∈ Set.range complexScalar := by
  constructor
  · intro h
    simpa using h 1
  · rintro ⟨w, rfl⟩ z
    exact ⟨w * z, map_mul complexScalar w z⟩

/-- One nonzero decoded scalar already detects the same restriction. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.nonzero_scalar_preserved_iff
theorem nonzero_scalar_preserved_iff (q : ℍ) {z : ℂ} (hz : z ≠ 0) :
    q * complexScalar z ∈ Set.range complexScalar ↔ q ∈ Set.range complexScalar := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w * z⁻¹, ?_⟩
    rw [map_mul, map_inv₀, hw, mul_assoc,
      mul_inv_cancel₀ (complexScalar_nonzero hz), mul_one]
  · intro h
    exact (scalar_line_preserved_iff q).2 h z

/-- The j-transported complex coefficient has zero original real/i projection. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.scalarProjection_j_mul
theorem scalarProjection_j_mul (z : ℂ) :
    scalarProjection (jUnit * complexScalar z) = 0 := by
  apply Complex.ext <;> simp [scalarProjection, complexScalar, jUnit]

/-- No nonzero value of the actual scalar line survives j-transport inside
that same line. This does not assert that the quaternion-valued readout vanishes. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.j_moves_nonzero_scalar
theorem j_moves_nonzero_scalar {z : ℂ} (hz : z ≠ 0) :
    jUnit * complexScalar z ∉ Set.range complexScalar := by
  rintro ⟨w, hw⟩
  have hj := congrArg (fun a : ℍ => a.imJ) hw
  have hk := congrArg (fun a : ℍ => a.imK) hw
  apply hz
  apply Complex.ext
  · simpa [complexScalar, jUnit] using hj.symm
  · simpa [complexScalar, jUnit] using hk.symm

/-- Applied to the same produced marker, the quaternionic j-transport moves
its decoded nonzero value out of the original complex scalar line. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.actual_marker_j_not_scalar
theorem actual_marker_j_not_scalar {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hanchor : s.direction = ![1, 0]) :
    axisReadout (anchorTransport jPhase
      (complexVector (directionFromSection (1 / 2 : ℂ)
        (((gluedProposal compact (Option Index)).successor (enrich s)).content none : Section))))
      ∉ Set.range complexScalar := by
  rw [axisReadout_transport, actual_marker_readout s hanchor]
  exact j_moves_nonzero_scalar (decodedPhase_nonzero hs)

/-- Conjugation acts differently from the input's left multiplication: it
preserves the complex slice setwise but reverses its phase. -/
-- Review role: MAIN | QuaternionicProducedLineTransport.j_conjugates_complexScalar
theorem j_conjugates_complexScalar (z : ℂ) :
    jUnit * complexScalar z * star jUnit = complexScalar (star z) := by
  apply Quaternion.ext <;> simp [complexScalar, jUnit]

end Drk.FPL.QuaternionicProducedLineTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
