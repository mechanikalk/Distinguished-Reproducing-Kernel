import Drk.Papers.NoFreeParameters.CarriedFrameEquivalence
import Drk.Papers.NoFreeParameters.QuaternionicDeterminantExtension

/-!
Rigidity of the actual finite complex input action. A valid carried anchor
and determinant phase determine the entire C2 frame, so two unitary input
transports with the same whole-state destination are identical. For the
axial packet, the full phase-advanced destination therefore selects exactly
diag(1,zeta), including its quarter input diag(1,i).

This proves uniqueness after the destination or its anchor/phase effects
have been identified. It does not infer those effects for an unrelated
kernel lift from Realizes, trivial stabilizers, or uniqueness alone. The
transport group is the existing finite U(2) input group, not the full unitary
group of an arbitrary RKHS. Quaternionic inversion conjugacy is incompatible
with this specified quarter input inside that same finite group.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualPhaseInputRigidity

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open CarriedFrameEquivalence ActualPhaseCharacter PhaseSectionCalculation
open QuaternionicPhaseEmbedding (iCircle iCircle_coe)
open QuaternionicDeterminantExtension

/-- Equality of whole transported states identifies the finite unitary
input matrices. The valid anchor and phase suffice; no independent companion
transport or conditions on extra indexed content are needed. -/
-- Review role: MAIN | ActualPhaseInputRigidity.transportState_injective
theorem transportState_injective {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : ValidFrame s) :
    Function.Injective (fun U : TransportGroup => transportState compact Index U s) := by
  intro U V h
  have hanchor := congrArg (fun t : State compact Index => t.direction) h
  have hphase := congrArg (fun t : State compact Index => t.phase) h
  change (U : Matrix (Fin 2) (Fin 2) ℂ).mulVec s.direction =
    (V : Matrix (Fin 2) (Fin 2) ℂ).mulVec s.direction at hanchor
  change (U : Matrix (Fin 2) (Fin 2) ℂ).det * s.phase =
    (V : Matrix (Fin 2) (Fin 2) ℂ).det * s.phase at hphase
  apply Subtype.ext
  exact (coordinateChange_unique hs.1 hs.2 U U.property.1 hanchor hphase).trans
    (coordinateChange_unique hs.1 hs.2 V V.property.1 rfl rfl).symm

/-- The actual coordinate anchor fixed and the carried phase advanced by
zeta uniquely select the anchor-fixing circle matrix. This is an input action
statement, not an identification with a relative return. -/
-- Review role: MAIN | ActualPhaseInputRigidity.eq_axisEmbedding_of_anchor_phase
theorem eq_axisEmbedding_of_anchor_phase (U : TransportGroup) (ζ : unitary ℂ)
    {δ : ℂ} (hδ : ‖δ‖ = 1)
    (hanchor : (U : Matrix (Fin 2) (Fin 2) ℂ).mulVec (![1, 0] : Vec) = ![1, 0])
    (hphase : character U * δ = (ζ : ℂ) * δ) : U = axisEmbedding ζ := by
  have hu : ∑ j, Complex.normSq ((![1, 0] : Vec) j) = 1 := by
    norm_num [Fin.sum_univ_two]
  have ha : (axisEmbedding ζ : Matrix (Fin 2) (Fin 2) ℂ).mulVec
      (![1, 0] : Vec) = ![1, 0] := by
    ext j
    fin_cases j <;> simp [axisEmbedding, mulVec, dotProduct, Fin.sum_univ_two]
  have hp : (axisEmbedding ζ : Matrix (Fin 2) (Fin 2) ℂ).det * δ = (ζ : ℂ) * δ := by
    change character (axisEmbedding ζ) * δ = _
    rw [character_axisEmbedding]
  apply Subtype.ext
  exact (coordinateChange_unique hδ hu U U.property.1 hanchor hphase).trans
    (coordinateChange_unique hδ hu (axisEmbedding ζ) (axisEmbedding ζ).property.1 ha hp).symm

/-- The complete phase-advanced axial packet identifies exactly one actual
input transport. The reverse direction is calculated on every retained
indexed section, so the statement concerns the full packet. -/
-- Review role: MAIN | ActualPhaseInputRigidity.axis_transport_eq_iff
theorem axis_transport_eq_iff (compact : Bool) (Index : Type*)
    (U : TransportGroup) (ζ : unitary ℂ) (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    transportState compact Index U (phaseAxisCandidate compact Index δ r) =
      phaseAxisCandidate compact Index ((ζ : ℂ) * δ) r ↔ U = axisEmbedding ζ := by
  constructor
  · intro h
    apply eq_axisEmbedding_of_anchor_phase U ζ hδ
    · exact congrArg (fun t : State compact Index => t.direction) h
    · exact congrArg (fun t : State compact Index => t.phase) h
  · rintro rfl
    exact axis_transport compact Index ζ δ r

/-- No actual finite unitary inverting pair can realize the SAME full
quarter-phase input of an admitted axial packet. Its destination forces
Ui=diag(1,i), whose determinant violates the inversion relation. The required
destination equality remains explicit; it is not supplied by convergence. -/
-- Review role: MAIN | ActualPhaseInputRigidity.no_inverting_pair_of_phase_packet_transport
theorem no_inverting_pair_of_phase_packet_transport
    (compact : Bool) (Index : Type*) (Ui Uj : TransportGroup)
    (hflip : Uj * Ui * Uj⁻¹ = Ui⁻¹) (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ)
    (hinput : transportState compact Index Ui (phaseAxisCandidate compact Index δ r) =
      phaseAxisCandidate compact Index (Complex.I * δ) r) : False := by
  have hUi : Ui = axisEmbedding iCircle :=
    (axis_transport_eq_iff compact Index Ui iCircle δ hδ r).mp hinput
  have hsq := determinant_square_of_inverting_pair Ui Uj hflip
  rw [hUi, character_axisEmbedding, iCircle_coe, Complex.I_mul_I] at hsq
  norm_num at hsq

end Drk.FPL.ActualPhaseInputRigidity
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
