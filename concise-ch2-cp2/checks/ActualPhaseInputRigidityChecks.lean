import Drk.Papers.NoFreeParameters.ActualPhaseInputRigidity
import Drk.Papers.NoFreeParameters.ActualInputIsotropy
import Drk.Papers.NoFreeParameters.QuaternionicKernelLiftAudit

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ActualPhaseCharacter PhaseSectionCalculation ActualPhaseInputRigidity
open QuaternionicPhaseEmbedding (iCircle iCircle_coe)

-- The full packet, with every retained coefficient unchanged, has exactly
-- the calculated quarter input destination.
example (compact : Bool) (Index : Type*) (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    transportState compact Index (axisEmbedding iCircle) (phaseAxisCandidate compact Index δ r) =
      phaseAxisCandidate compact Index (Complex.I * δ) r := by
  exact (axis_transport_eq_iff compact Index (axisEmbedding iCircle) iCircle δ hδ r).mpr rfl

-- Full orbit injectivity also identifies the unique matrix implementing
-- the actual continuous phase-curve destination of an axial packet.
example (compact : Bool) (Index : Type*) (U : TransportGroup)
    (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) (t : ℝ)
    (hinput : transportState compact Index U (phaseAxisCandidate compact Index δ r) =
      phaseCurve compact Index (phaseAxisCandidate compact Index δ r) t) :
    U = axisEmbedding (realPhase t) := by
  apply transportState_injective (phaseAxisCandidate_admitted compact Index δ hδ r).2
  exact hinput.trans (axis_transport_eq_phaseCurve compact Index δ r t).symm

-- The explicit quaternionic inversion pair preserves the scalar kernels,
-- but cannot implement the full actual quarter-phase input destination.
example (compact : Bool) (Index : Type*) (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    transportState compact Index QuaternionicKernelLiftAudit.iTransport
        (phaseAxisCandidate compact Index δ r) ≠
      phaseAxisCandidate compact Index (Complex.I * δ) r := by
  intro h
  exact no_inverting_pair_of_phase_packet_transport compact Index
    QuaternionicKernelLiftAudit.iTransport QuaternionicKernelLiftAudit.jTransport
    QuaternionicKernelLiftAudit.inverting_relation δ hδ r h

-- Trivial input stabilizers give uniqueness for a KNOWN destination. They
-- do not make all unitary transports identical: this actual quarter input
-- has a different destination from the identity at the same valid packet.
example (compact : Bool) (Index : Type*) (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    transportState compact Index (axisEmbedding iCircle) (phaseAxisCandidate compact Index δ r) ≠
      transportState compact Index (1 : TransportGroup) (phaseAxisCandidate compact Index δ r) := by
  intro h
  have he := transportState_injective (phaseAxisCandidate_admitted compact Index δ hδ r).2 h
  have hd := congrArg character he
  rw [character_axisEmbedding, iCircle_coe, map_one] at hd
  have him := congrArg Complex.im hd
  norm_num at him

#print axioms transportState_injective
#print axioms eq_axisEmbedding_of_anchor_phase
#print axioms axis_transport_eq_iff
#print axioms no_inverting_pair_of_phase_packet_transport
