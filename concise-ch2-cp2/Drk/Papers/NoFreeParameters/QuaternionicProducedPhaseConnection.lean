import Drk.Papers.NoFreeParameters.QuaternionicPhaseEmbedding
import Drk.Papers.NoFreeParameters.ProducedPhaseCharacter
import Drk.Papers.NoFreeParameters.ProducedScalarCocycle

/-!
The same-weight restriction for an extension of the actual produced-content
decoder. The actual circle diag(1,zeta) embeds in quaternionic anchor transport
diag(1,q); it is not replaced by the balanced complex two-dimensional circle.

Agreement of full-input transport and the produced scalar readout forces the
candidate's ratio on this circle to be exactly zeta. If that ratio is a global
character, quaternionic inversion conjugacy contradicts the quarter phase.

The readout agreement and input intertwining are explicit construction
obligations. State independence of ratios is separate: composition alone gives
a cocycle. This module does not derive those obligations for an arbitrary
quaternionic DRK realization, or add them to ClosureProposal.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicProducedPhaseConnection

open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ProducedPhaseCharacter QuaternionicPhaseEmbedding

variable {compact : Bool} {Index S : Type*}

/-- The actual nonzero produced-content decoder has weight one on the same
circle that embeds in quaternionic anchor transport. -/
-- Review role: BRIDGE | QuaternionicProducedPhaseConnection.decoded_axis_weight
theorem decoded_axis_weight (ζ : unitary ℂ) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    decodedPhase (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s) =
      (ζ : ℂ) * decodedPhase s := by
  rw [decodedPhase_transport _ (ActualPhaseCharacter.axisEmbedding ζ).property.1 hs]
  congr 1
  exact ActualPhaseCharacter.character_axisEmbedding ζ

variable [MulAction QuaternionicPhaseCharacter.PhaseGroup S]

/-- Intertwining one packet's circle orbit and agreeing on the actual decoded
content determines the candidate ratio. No character is assumed here. -/
-- Review role: MAIN | QuaternionicProducedPhaseConnection.ratio_on_actual_circle
theorem ratio_on_actual_circle (decode : S → ℂ) (embed : State compact Index → S)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hread : ∀ t, GluedAdmitted compact Index t → decode (embed t) = decodedPhase t)
    (hinput : ∀ ζ : unitary ℂ,
      circleEmbedding ζ • embed s =
        embed (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s))
    (ζ : unitary ℂ) :
    ProducedScalarCocycle.ratio decode (circleEmbedding ζ) (embed s) = (ζ : ℂ) := by
  unfold ProducedScalarCocycle.ratio
  rw [hinput ζ, hread _ (transportState_admitted compact Index _
    (ActualPhaseCharacter.axisEmbedding ζ).property.1 hs), hread s hs,
    decoded_axis_weight ζ hs]
  exact mul_div_cancel_right₀ _ (decodedPhase_nonzero hs)

/-- Any character describing this same scalar transport must restrict to the
actual weight one. Its weight is a conclusion, not an additional premise. -/
-- Review role: MAIN | QuaternionicProducedPhaseConnection.character_extends_actual_weight
theorem character_extends_actual_weight
    (decode : S → ℂ) (embed : State compact Index → S)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hread : ∀ t, GluedAdmitted compact Index t → decode (embed t) = decodedPhase t)
    (hinput : ∀ ζ : unitary ℂ,
      circleEmbedding ζ • embed s =
        embed (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s))
    (χ : QuaternionicPhaseCharacter.PhaseGroup →* ℂ)
    (hweight : ∀ g, decode (g • embed s) = χ g * decode (embed s))
    (ζ : unitary ℂ) : χ (circleEmbedding ζ) = (ζ : ℂ) := by
  have hne : decode (embed s) ≠ 0 := by
    rw [hread s hs]
    exact decodedPhase_nonzero hs
  exact (ProducedScalarCocycle.ratio_of_weight decode (circleEmbedding ζ)
    (embed s) _ hne (hweight _)).symm.trans
      (ratio_on_actual_circle decode embed hs hread hinput ζ)

/-- Quaternionic conjugation obstructs a character extending the actual
produced-content decoder. This does not obstruct a state-dependent cocycle. -/
-- Review role: MAIN | QuaternionicProducedPhaseConnection.no_character_for_same_decoder
theorem no_character_for_same_decoder
    (decode : S → ℂ) (embed : State compact Index → S)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hread : ∀ t, GluedAdmitted compact Index t → decode (embed t) = decodedPhase t)
    (hinput : ∀ ζ : unitary ℂ,
      circleEmbedding ζ • embed s =
        embed (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s))
    (χ : QuaternionicPhaseCharacter.PhaseGroup →* ℂ)
    (hweight : ∀ g, decode (g • embed s) = χ g * decode (embed s)) : False := by
  have hi := character_extends_actual_weight decode embed hs hread hinput χ hweight iCircle
  rw [circleEmbedding_i, iCircle_coe] at hi
  exact QuaternionicPhaseCharacter.no_standard_phase_weight χ hi

/-- Constructing the character from nonzero scalar ratios exposes the exact
extra obligation: such ratios cannot be independent of the complete input
while retaining the calculated actual weight on its embedded circle. -/
-- Review role: MAIN | QuaternionicProducedPhaseConnection.same_decoder_forces_state_dependent_ratio
theorem same_decoder_forces_state_dependent_ratio
    (decode : S → ℂ) (hdecode : ∀ t, decode t ≠ 0)
    (embed : State compact Index → S)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hread : ∀ t, GluedAdmitted compact Index t → decode (embed t) = decodedPhase t)
    (hinput : ∀ ζ : unitary ℂ,
      circleEmbedding ζ • embed s =
        embed (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s)) :
    ¬ ∀ (g : QuaternionicPhaseCharacter.PhaseGroup) (t : S),
      ProducedScalarCocycle.ratio decode g t =
        ProducedScalarCocycle.ratio decode g (embed s) := by
  intro hind
  apply no_character_for_same_decoder decode embed hs hread hinput
    (ProducedScalarCocycle.character decode hdecode (embed s) hind)
  intro g
  exact ProducedScalarCocycle.ratio_transport decode g (embed s) (hdecode _)

end Drk.FPL.QuaternionicProducedPhaseConnection
