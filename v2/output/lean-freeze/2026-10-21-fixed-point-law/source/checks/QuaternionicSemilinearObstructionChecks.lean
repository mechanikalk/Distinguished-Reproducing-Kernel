import Drk.Papers.NoFreeParameters.QuaternionicSemilinearObstruction

set_option backward.isDefEq.respectTransparency false
open Drk.FPL QuaternionicSemilinearObstruction QuaternionicPhaseCharacter
open QuaternionicPhaseEmbedding GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedPhaseCharacter ActualSuccessorCovariance

example (J : ℂ →ₗ[ℝ] ℂ)
    (hanti : ∀ z, J (Complex.I * z) = -Complex.I * J z)
    (hsquare : ∀ z, J (J z) = -z) : False :=
  no_antilinear_negative_square J hanti hsquare

example (ρ : PhaseGroup →* Module.End ℝ ℂ) {d : ℂ} (hd : d ≠ 0)
    (hcircle : ∀ ζ : unitary ℂ, ρ (circleEmbedding ζ) d = (ζ : ℂ) * d) : False :=
  no_real_representation_on_phase_orbit ρ hd hcircle

example {compact : Bool} {Index S : Type*} [MulAction PhaseGroup S]
    (decode : S → ℂ) (embed : State compact Index → S)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hread : ∀ t, GluedAdmitted compact Index t → decode (embed t) = decodedPhase t)
    (hinput : ∀ ζ : unitary ℂ,
      circleEmbedding ζ • embed s =
        embed (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s))
    (ρ : PhaseGroup →* Module.End ℝ ℂ)
    (htransport : ∀ g, decode (g • embed s) = ρ g (decode (embed s))) : False :=
  no_real_transport_for_actual_decoder decode embed hs hread hinput ρ htransport

#print axioms antilinear_formula
#print axioms antilinear_square_re
#print axioms no_antilinear_negative_square
#print axioms j_square_eq_i_square
#print axioms j_mul_i
#print axioms no_real_representation_weight_one
#print axioms rotation_from_one_phase
#print axioms no_real_representation_on_phase_orbit
#print axioms no_real_transport_for_actual_decoder
