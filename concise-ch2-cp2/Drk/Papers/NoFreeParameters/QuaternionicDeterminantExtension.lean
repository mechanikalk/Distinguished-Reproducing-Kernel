import Drk.Papers.NoFreeParameters.QuaternionicProducedPhaseConnection

/-!
A lift of the quaternionic unit group into the ACTUAL complex unitary input
transport group automatically has a determinant character. That determinant
cannot retain the actual weight-one circle. In particular no such group lift
agrees even with the quarter-phase produced-content orbit of one admitted
state. The weight is recovered by cancellation of its nonzero decoded phase.

This excludes specified lifts into the same complex input group. It does not
derive such a lift for a hypothetical quaternionic realization, does not
identify input transport with relative return, and does not exclude transport
on a different or merely real-linear carrier.
-/

noncomputable section
namespace Drk.FPL.QuaternionicDeterminantExtension

open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
  ActualPhaseCharacter QuaternionicPhaseCharacter QuaternionicPhaseEmbedding
  ProducedPhaseCharacter QuaternionicProducedPhaseConnection

/-- Only two actual input matrices and the required quaternionic conjugacy
relation are needed to constrain their determinant, not a global group lift. -/
-- Review role: MAIN | QuaternionicDeterminantExtension.determinant_square_of_inverting_pair
theorem determinant_square_of_inverting_pair (Ui Uj : TransportGroup)
    (hflip : Uj * Ui * Uj⁻¹ = Ui⁻¹) :
    character Ui * character Ui = 1 := by
  have hchar : character Ui = character Ui⁻¹ := by
    have h := character_conjugation character Uj Ui
    rw [hflip] at h
    exact h.symm
  calc
    character Ui * character Ui = character Ui * character Ui⁻¹ := by rw [← hchar]
    _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

/-- Two proposed actual input transports cannot both satisfy quaternionic
inversion conjugacy and the nonzero produced decoder's actual quarter weight. -/
-- Review role: MAIN | QuaternionicDeterminantExtension.no_decoded_quarter_for_inverting_pair
theorem no_decoded_quarter_for_inverting_pair (Ui Uj : TransportGroup)
    (hflip : Uj * Ui * Uj⁻¹ = Ui⁻¹) {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hweight : decodedPhase (transportState compact Index Ui s) =
      Complex.I * decodedPhase s) : False := by
  rw [decodedPhase_transport _ Ui.property.1 hs] at hweight
  have hdet : character Ui = Complex.I :=
    mul_right_cancel₀ (decodedPhase_nonzero hs) hweight
  have hsq := determinant_square_of_inverting_pair Ui Uj hflip
  rw [hdet, Complex.I_mul_I] at hsq
  norm_num at hsq

/-- The whole complex input-group lift supplies its own multiplicative
determinant; its quarter value cannot be the actual weight one. -/
-- Review role: MAIN | QuaternionicDeterminantExtension.no_determinant_quarter_lift
theorem no_determinant_quarter_lift (L : PhaseGroup →* TransportGroup) :
    character (L iPhase) ≠ Complex.I := by
  exact no_standard_phase_weight (character.comp L)

/-- Therefore even agreement at the quarter phase with the actual
anchor-fixing input matrix is impossible. -/
-- Review role: MAIN | QuaternionicDeterminantExtension.no_axis_quarter_lift
theorem no_axis_quarter_lift (L : PhaseGroup →* TransportGroup) :
    L iPhase ≠ axisEmbedding iCircle := by
  intro h
  apply no_determinant_quarter_lift L
  rw [h, character_axisEmbedding, iCircle_coe]

/-- A fortiori the full actual input circle has no quaternionic group lift
inside this same complex unitary transport group. -/
-- Review role: BRIDGE | QuaternionicDeterminantExtension.no_axis_circle_lift
theorem no_axis_circle_lift (L : PhaseGroup →* TransportGroup) :
    ¬ ∀ ζ : unitary ℂ, L (circleEmbedding ζ) = axisEmbedding ζ := by
  intro h
  apply no_axis_quarter_lift L
  simpa only [circleEmbedding_i] using h iCircle

/-- Equality of one actual produced-phase readout determines the determinant
weight of a putative lift; no independent character-weight premise is used. -/
-- Review role: MAIN | QuaternionicDeterminantExtension.determinant_of_decoded_orbit_agreement
theorem determinant_of_decoded_orbit_agreement
    (L : PhaseGroup →* TransportGroup) {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (ζ : unitary ℂ)
    (hread : decodedPhase (transportState compact Index (L (circleEmbedding ζ)) s) =
      decodedPhase (transportState compact Index (axisEmbedding ζ) s)) :
    character (L (circleEmbedding ζ)) = (ζ : ℂ) := by
  rw [decodedPhase_transport _ (L (circleEmbedding ζ)).property.1 hs,
    decoded_axis_weight ζ hs] at hread
  exact mul_right_cancel₀ (decodedPhase_nonzero hs) hread

/-- The actual decoded orbit at the quarter phase already obstructs the
entire proposed quaternionic-to-complex input group lift. -/
-- Review role: MAIN | QuaternionicDeterminantExtension.no_decoded_quarter_orbit_lift
theorem no_decoded_quarter_orbit_lift
    (L : PhaseGroup →* TransportGroup) {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    decodedPhase (transportState compact Index (L iPhase) s) ≠
      decodedPhase (transportState compact Index (axisEmbedding iCircle) s) := by
  intro hread
  have hflip : L jPhase * L iPhase * (L jPhase)⁻¹ = (L iPhase)⁻¹ := by
    simpa using congrArg L j_conjugates_i_to_inverse
  apply no_decoded_quarter_for_inverting_pair (L iPhase) (L jPhase) hflip hs
  simpa only [decoded_axis_weight iCircle hs, iCircle_coe] using hread

/-- Agreement of the entire produced-content phase orbit is thus impossible,
without requiring equality of states or equality of their transport matrices. -/
-- Review role: BRIDGE | QuaternionicDeterminantExtension.no_decoded_circle_orbit_lift
theorem no_decoded_circle_orbit_lift
    (L : PhaseGroup →* TransportGroup) {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    ¬ ∀ ζ : unitary ℂ,
      decodedPhase (transportState compact Index (L (circleEmbedding ζ)) s) =
        decodedPhase (transportState compact Index (axisEmbedding ζ) s) := by
  intro h
  apply no_decoded_quarter_orbit_lift L hs
  simpa only [circleEmbedding_i] using h iCircle

end Drk.FPL.QuaternionicDeterminantExtension
