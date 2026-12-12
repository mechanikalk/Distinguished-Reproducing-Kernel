import Drk.Papers.NoFreeParameters.QuaternionicDeterminantExtension

noncomputable section
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
  ActualPhaseCharacter QuaternionicPhaseCharacter QuaternionicPhaseEmbedding
  ProducedPhaseCharacter QuaternionicDeterminantExtension

-- The finite obstruction requires only the two transport images, not a
-- representation of the entire quaternionic group.
example (Ui Uj : TransportGroup) (hflip : Uj * Ui * Uj⁻¹ = Ui⁻¹)
    {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (hweight : decodedPhase (transportState compact Index Ui s) =
      Complex.I * decodedPhase s) : False :=
  no_decoded_quarter_for_inverting_pair Ui Uj hflip hs hweight

example (L : PhaseGroup →* TransportGroup) :
    L iPhase ≠ axisEmbedding iCircle := no_axis_quarter_lift L

example (L : PhaseGroup →* TransportGroup) {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    decodedPhase (transportState compact Index (L iPhase) s) ≠
      decodedPhase (transportState compact Index (axisEmbedding iCircle) s) :=
  no_decoded_quarter_orbit_lift L hs

example (L : PhaseGroup →* TransportGroup) {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    ¬ ∀ ζ : unitary ℂ,
      decodedPhase (transportState compact Index (L (circleEmbedding ζ)) s) =
        decodedPhase (transportState compact Index (axisEmbedding ζ) s) :=
  no_decoded_circle_orbit_lift L hs

#print axioms no_determinant_quarter_lift
#print axioms determinant_square_of_inverting_pair
#print axioms no_decoded_quarter_for_inverting_pair
#print axioms no_axis_quarter_lift
#print axioms no_axis_circle_lift
#print axioms determinant_of_decoded_orbit_agreement
#print axioms no_decoded_quarter_orbit_lift
#print axioms no_decoded_circle_orbit_lift
