import Drk.Papers.NoFreeParameters.ProducedBoundaryResponse

/-!
Separate the actual quarter return from the primitive phase variation in the
implemented CH2/CP2 construction. If u is the entering anchor and q = Q u is
its actual produced anchor, the same calculated square Q^2 = -I gives
Q q = -u. This is horizontal at q, whereas the actual phase response is i q.

Consequently the real metric readout paired with Q q misses that phase
response. Pairing with Q u = q is radial and vanishes on every sphere tangent
at q. These are identities of this existing construction, not exclusions of
another realization or a field-neutral full-datum necessity theorem. The
real pairing is the Euclidean coordinate pairing; no inner-product instance
is assigned to the sup-normed function type.
-/

noncomputable section
namespace Drk.FPL.ActualGeneratorSector

open Matrix KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualPhaseResponseLine

variable {compact : Bool} {Index : Type*}

/-- The maintained Hermitian pairing, viewed as a real Euclidean metric. -/
-- Review role: SUPPORT | ActualGeneratorSector.realPairing
def realPairing (u v : Vec) : ℝ := (overlap u v).re

/-- This is the direction of the literal successor, not a chosen response. -/
-- Review role: BRIDGE | ActualGeneratorSector.actual_return_on_input
theorem actual_return_on_input (s : State compact Index) :
    (sharedReturn s.phase s.direction).mulVec s.direction = producedAnchor s := rfl

/-- Apply the same actual return a second time, using its calculated square. -/
-- Review role: BRIDGE | ActualGeneratorSector.actual_return_on_output
theorem actual_return_on_output {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    (sharedReturn s.phase s.direction).mulVec (producedAnchor s) = -s.direction := by
  rw [← actual_return_on_input s, Matrix.mulVec_mulVec]
  have hQ : sharedReturn s.phase s.direction * sharedReturn s.phase s.direction = -1 :=
    CarriedAnchorFrame.tangentGenerator_square hs.2.1 hs.2.2
  rw [hQ, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- The return applied at its output points horizontally at that output. -/
-- Review role: DIAGNOSTIC | ActualGeneratorSector.actual_return_output_horizontal
theorem actual_return_output_horizontal {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    Horizontal (producedAnchor s)
      ((sharedReturn s.phase s.direction).mulVec (producedAnchor s)) := by
  rw [actual_return_on_output hs]
  have h : overlap s.direction (producedAnchor s) = 0 := actual_input_horizontal hs
  change overlap (-s.direction) (producedAnchor s) = 0
  simpa [overlap] using congrArg Neg.neg h

/-- The horizontal vector is nonzero, despite failing to detect the phase. -/
-- Review role: DIAGNOSTIC | ActualGeneratorSector.actual_return_output_nonzero
theorem actual_return_output_nonzero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    (sharedReturn s.phase s.direction).mulVec (producedAnchor s) ≠ 0 := by
  rw [actual_return_on_output hs, neg_ne_zero]
  exact carried_direction_nonzero compact Index hs.2

/-- The real Qq readout annihilates the actual nonzero primitive phase response. -/
-- Review role: DIAGNOSTIC | ActualGeneratorSector.actual_return_output_pairing_phase_zero
theorem actual_return_output_pairing_phase_zero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    realPairing ((sharedReturn s.phase s.direction).mulVec (producedAnchor s))
      (responseVector s) = 0 := by
  let w := (sharedReturn s.phase s.direction).mulVec (producedAnchor s)
  have horth : overlap w (producedAnchor s) = 0 := actual_return_output_horizontal hs
  have hpair : overlap w (Complex.I • producedAnchor s) =
      star Complex.I * overlap w (producedAnchor s) := by
    simp [overlap]
    ring
  rw [actual_response_is_vertical hs]
  change (overlap w (Complex.I • producedAnchor s)).re = 0
  rw [hpair, horth, mul_zero]
  rfl

/-- The direct Qu readout is radial at q, so every sphere tangent kills it. -/
-- Review role: DIAGNOSTIC | ActualGeneratorSector.actual_return_input_pairing_tangent_zero
theorem actual_return_input_pairing_tangent_zero (s : State compact Index) {v : Vec}
    (hv : SphereTangent (producedAnchor s) v) :
    realPairing ((sharedReturn s.phase s.direction).mulVec s.direction) v = 0 := by
  rw [actual_return_on_input s, realPairing]
  have hswap : overlap (producedAnchor s) v = star (overlap v (producedAnchor s)) := by
    simp [overlap, mul_comm]
  rw [hswap]
  exact hv

/-- In particular the radial readout misses the same actual phase response. -/
-- Review role: DIAGNOSTIC | ActualGeneratorSector.actual_return_input_pairing_phase_zero
theorem actual_return_input_pairing_phase_zero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    realPairing ((sharedReturn s.phase s.direction).mulVec s.direction)
      (responseVector s) = 0 :=
  actual_return_input_pairing_tangent_zero s (actual_contact_response hs).2

end Drk.FPL.ActualGeneratorSector
