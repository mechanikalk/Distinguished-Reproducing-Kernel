import Drk.Papers.NoFreeParameters.QuaternionicProducedPhaseConnection

set_option backward.isDefEq.respectTransparency false
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ProducedPhaseCharacter QuaternionicPhaseEmbedding QuaternionicProducedPhaseConnection

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    decodedPhase (transportState compact Index
      (ActualPhaseCharacter.axisEmbedding iCircle) s) = Complex.I * decodedPhase s :=
  decoded_axis_weight iCircle hs

example {compact : Bool} {Index S : Type*}
    [MulAction QuaternionicPhaseCharacter.PhaseGroup S]
    (decode : S → ℂ) (embed : State compact Index → S)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hread : ∀ t, GluedAdmitted compact Index t → decode (embed t) = decodedPhase t)
    (hinput : ∀ ζ : unitary ℂ,
      circleEmbedding ζ • embed s =
        embed (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s)) :
    ProducedScalarCocycle.ratio decode QuaternionicPhaseCharacter.iPhase (embed s) =
      Complex.I := by
  simpa only [circleEmbedding_i, iCircle_coe] using
    ratio_on_actual_circle decode embed hs hread hinput iCircle

example {compact : Bool} {Index S : Type*}
    [MulAction QuaternionicPhaseCharacter.PhaseGroup S]
    (decode : S → ℂ) (hdecode : ∀ t, decode t ≠ 0)
    (embed : State compact Index → S)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hread : ∀ t, GluedAdmitted compact Index t → decode (embed t) = decodedPhase t)
    (hinput : ∀ ζ : unitary ℂ,
      circleEmbedding ζ • embed s =
        embed (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s)) :
    ¬ ∀ (g : QuaternionicPhaseCharacter.PhaseGroup) (t : S),
      ProducedScalarCocycle.ratio decode g t =
        ProducedScalarCocycle.ratio decode g (embed s) :=
  same_decoder_forces_state_dependent_ratio decode hdecode embed hs hread hinput

#print axioms decoded_axis_weight
#print axioms ratio_on_actual_circle
#print axioms character_extends_actual_weight
#print axioms no_character_for_same_decoder
#print axioms same_decoder_forces_state_dependent_ratio
