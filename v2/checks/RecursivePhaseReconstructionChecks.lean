import Drk.Papers.NoFreeParameters.RecursivePhaseReconstruction

noncomputable section
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport
open Drk.FPL.ProducedPhaseReconstruction Drk.FPL.RecursivePhaseReconstruction

#print axioms marker_at_each_event
#print axioms carried_phase_at_each_event
#print axioms direction_reconstructed_at_each_event
#print axioms phase_reconstructed_at_each_event
#print axioms decoded_entering_frame_det_at_each_event
#print axioms reconstructed_successor_frame_at_each_event
#print axioms reconstructed_successor_frame_det_at_each_event
#print axioms actual_transport_det_at_each_event
#print axioms actual_output_at_each_event
#print axioms presentation_phase_reconstructed_at_each_event
#print axioms same_presentations_reconstruct_at_each_event
#print axioms transverse_at_each_event
#print axioms decoded_transverse_at_each_event
#print axioms same_presentations_transverse_at_each_event

-- At the fourth output, reconstruction still uses the entering third anchor.
-- It does not assert recovery from the fourth section by itself.
example (compact : Bool) (Index : Type*) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    phaseFromProduced (((gluedProposal compact Index).successor^[3]) s).direction r
      ((((gluedProposal compact Index).successor^[4]) s).content i : Section) = s.phase := by
  exact phase_reconstructed_at_each_event compact Index hs i hr hsection 3

-- The fourth anchor is transverse to the third even though the four-step
-- return may bring it back to the initial anchor. No marker is assumed here.
example (compact : Bool) (Index : Type*) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    ¬ ∃ a : ℂ, (((gluedProposal compact Index).successor^[4]) s).direction =
      a • (((gluedProposal compact Index).successor^[3]) s).direction := by
  exact transverse_at_each_event compact Index hs 3
