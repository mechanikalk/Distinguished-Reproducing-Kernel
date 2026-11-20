import Drk.Papers.NoFreeParameters.ProducedPhaseReconstruction
import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations

/-!
Recursive phase reconstruction for the existing CH2 / CP2 successor.

One retained indexed section marks a nonzero scalar multiple of the current
anchor. The SAME successor preserves that relation at every event; all other
indexed content remains unrestricted and is transported by the same action.
At event m, reconstruction uses the ENTERING anchor together with the NEXT
produced marker section. It is not phase recovery from output content alone:
fixed-coordinate phase witnesses can vanish at even events.

The decoded entering frame and the reconstructed successor frame both have
determinant equal to the initial carried phase. The actual transport matrix
has determinant one. These are different matrices and different identities.
Exact finite presentations give the same reconstruction by equality of their
complete outputs, without a derivative/limit interchange. This module concerns
the constructed complex-dimension-two realization on both kernel branches;
it neither selects a universal DRK action nor introduces a time parameter.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RecursivePhaseReconstruction

open Matrix Filter GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier KernelSectionTransport ProducedPhaseReconstruction

variable (compact : Bool) (Index : Type*)

private theorem admitted_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    GluedAdmitted compact Index (((gluedProposal compact Index).successor^[m]) s) :=
  DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs m

/-- The same indexed marker remains tied to the CURRENT anchor after every
actual update; no other content slot is constrained or discarded. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.marker_at_each_event
theorem marker_at_each_event {s : State compact Index} (i : Index) (r : ℂ)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    ((((gluedProposal compact Index).successor^[m]) s).content i : Section) =
      kernelSection compact 3
        (r • (((gluedProposal compact Index).successor^[m]) s).direction) := by
  induction m with
  | zero => exact hsection
  | succ m ih =>
      simpa only [Function.iterate_succ_apply'] using
        actual_marker_section compact Index i r ih

/-- This actual successor carries the same determinant datum throughout its
discrete history; a varying input phase is not an event index. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.carried_phase_at_each_event
theorem carried_phase_at_each_event (s : State compact Index) (m : ℕ) :
    (((gluedProposal compact Index).successor^[m]) s).phase = s.phase := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      change (((gluedProposal compact Index).successor^[m]) s).phase = s.phase
      exact ih

/-- Spatial jets of the actual NEXT marker section reconstruct that event's
produced direction, with the original marker radius retained. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.direction_reconstructed_at_each_event
theorem direction_reconstructed_at_each_event {s : State compact Index}
    (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    directionFromSection r
        ((((gluedProposal compact Index).successor^[m + 1]) s).content i : Section) =
      (((gluedProposal compact Index).successor^[m + 1]) s).direction := by
  simpa only [Function.iterate_succ_apply'] using
    actual_direction_from_section compact Index i hr
      (marker_at_each_event compact Index i r hsection m)

/-- The entering anchor and next actual marker section reconstruct the initial
carried phase at EVERY event, without a supplied reconstruction equation. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.phase_reconstructed_at_each_event
theorem phase_reconstructed_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    phaseFromProduced (((gluedProposal compact Index).successor^[m]) s).direction r
        ((((gluedProposal compact Index).successor^[m + 1]) s).content i : Section) =
      s.phase := by
  calc
    _ = (((gluedProposal compact Index).successor^[m]) s).phase := by
      simpa only [Function.iterate_succ_apply'] using
        actual_phase_from_produced compact Index (admitted_at_each_event compact Index hs m)
          i hr (marker_at_each_event compact Index i r hsection m)
    _ = s.phase := carried_phase_at_each_event compact Index s m

/-- Consecutive anchors are noncollinear throughout this admitted history.
No retained-marker or transverse-motion hypothesis is needed. This compares
event m with event m+1, not every later event with the initial anchor. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.transverse_at_each_event
theorem transverse_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    ¬ ∃ a : ℂ, (((gluedProposal compact Index).successor^[m + 1]) s).direction =
      a • (((gluedProposal compact Index).successor^[m]) s).direction := by
  simpa only [Function.iterate_succ_apply'] using
    actual_successor_transverse compact Index (admitted_at_each_event compact Index hs m)

/-- The actual produced-section readout recovers that same transverse
direction at every event, using the marker propagated from the initial state. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.decoded_transverse_at_each_event
theorem decoded_transverse_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    ¬ ∃ a : ℂ, directionFromSection r
        ((((gluedProposal compact Index).successor^[m + 1]) s).content i : Section) =
      a • (((gluedProposal compact Index).successor^[m]) s).direction := by
  rw [direction_reconstructed_at_each_event compact Index i hr hsection m]
  exact transverse_at_each_event compact Index hs m

/-- The entering frame decoded from consecutive data has the carried phase
as determinant; it is not the determinant-one transport matrix. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.decoded_entering_frame_det_at_each_event
theorem decoded_entering_frame_det_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    (decodedFrame (((gluedProposal compact Index).successor^[m]) s).direction r
      ((((gluedProposal compact Index).successor^[m + 1]) s).content i : Section)).det =
      s.phase := by
  rw [decodedFrame_det]
  exact phase_reconstructed_at_each_event compact Index hs i hr hsection m

/-- The reconstructed successor frame is the same frame carried by the actual
next whole state, not a newly chosen companion or return. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.reconstructed_successor_frame_at_each_event
theorem reconstructed_successor_frame_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    reconstructedSuccessorFrame
        (((gluedProposal compact Index).successor^[m]) s).direction r
        ((((gluedProposal compact Index).successor^[m + 1]) s).content i : Section) =
      CarriedAnchorFrame.frame
        (((gluedProposal compact Index).successor^[m + 1]) s).phase
        (((gluedProposal compact Index).successor^[m + 1]) s).direction := by
  simpa only [Function.iterate_succ_apply'] using
    actual_reconstructed_successor_frame compact Index
      (admitted_at_each_event compact Index hs m) i hr
      (marker_at_each_event compact Index i r hsection m)

/-- The actual produced frame also retains the initial determinant phase. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.reconstructed_successor_frame_det_at_each_event
theorem reconstructed_successor_frame_det_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    (reconstructedSuccessorFrame
      (((gluedProposal compact Index).successor^[m]) s).direction r
      ((((gluedProposal compact Index).successor^[m + 1]) s).content i : Section)).det =
      s.phase := by
  rw [reconstructed_successor_frame_at_each_event compact Index hs i hr hsection m,
    CarriedAnchorFrame.frame_det _ (admitted_at_each_event compact Index hs (m + 1)).2.2]
  exact carried_phase_at_each_event compact Index s (m + 1)

/-- The SAME actual transport preserves determinants at each admitted event. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.actual_transport_det_at_each_event
theorem actual_transport_det_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    (stateGenerator (((gluedProposal compact Index).successor^[m]) s)).det = 1 := by
  have hm := admitted_at_each_event compact Index hs m
  exact sharedReturn_det_one _ _ hm.2.1 hm.2.2

/-- Reconstruction is attached to the exact returned pair at every actual
event, including the maintained canonical kernel and renewed whole state. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.actual_output_at_each_event
theorem actual_output_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    (gluedProposal compact Index).action (((gluedProposal compact Index).successor^[m]) s) =
      some (kernel compact 3, ((gluedProposal compact Index).successor^[m + 1]) s) :=
  DRK.RecursiveResponse.orbit_output (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs m

/-- Every allowed finite input expansion at an event gives the same decoded
phase by equality of its complete output. No spatial derivative is moved
through a presentation limit. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.presentation_phase_reconstructed_at_each_event
theorem presentation_phase_reconstructed_at_each_event {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ)
    (p : GeneratedSectionPresentations.Presentation
      (((gluedProposal compact Index).successor^[m]) s)) :
    phaseFromProduced (((gluedProposal compact Index).successor^[m]) s).direction r
        ((GeneratedSectionPresentations.value _ p).2.content i : Section) = s.phase := by
  rw [GeneratedSectionPresentations.value_eq_actual_output]
  simpa only [Function.iterate_succ_apply'] using
    phase_reconstructed_at_each_event compact Index hs i hr hsection m

/-- A proposal realizing these SAME generated presentations has the same
actual output and decoded phase. This does not compare different presentation
systems or infer the construction from abstract realization alone. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.same_presentations_reconstruct_at_each_event
theorem same_presentations_reconstruct_at_each_event
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (GeneratedSectionPresentations.presentations compact Index)
      atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    P.action (((gluedProposal compact Index).successor^[m]) s) =
      some (kernel compact 3, ((gluedProposal compact Index).successor^[m + 1]) s) ∧
      phaseFromProduced (((gluedProposal compact Index).successor^[m]) s).direction r
        ((P.successor (((gluedProposal compact Index).successor^[m]) s)).content i : Section) =
        s.phase ∧
      (reconstructedSuccessorFrame
        (((gluedProposal compact Index).successor^[m]) s).direction r
        ((P.successor (((gluedProposal compact Index).successor^[m]) s)).content i : Section)).det =
        s.phase ∧
      (stateGenerator (((gluedProposal compact Index).successor^[m]) s)).det = 1 := by
  have hout := (hreal _ _).mpr
    (((GeneratedSectionPresentations.presentations_realize compact Index) _ _).mp
      (actual_output_at_each_event compact Index hs m))
  have hnext := P.successor_of_output hout
  refine ⟨hout, ?_, ?_, actual_transport_det_at_each_event compact Index hs m⟩
  · rw [hnext]
    exact phase_reconstructed_at_each_event compact Index hs i hr hsection m
  · rw [hnext]
    exact reconstructed_successor_frame_det_at_each_event compact Index hs i hr hsection m

/-- Any action realizing these same generated presentations inherits the
noncollinear next anchor. Output agreement is derived from realization;
neither a marker section nor an independent mixing premise is supplied. -/
-- Review role: BRIDGE | RecursivePhaseReconstruction.same_presentations_transverse_at_each_event
theorem same_presentations_transverse_at_each_event
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (GeneratedSectionPresentations.presentations compact Index)
      atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (m : ℕ) :
    ¬ ∃ a : ℂ,
      (P.successor (((gluedProposal compact Index).successor^[m]) s)).direction =
        a • (((gluedProposal compact Index).successor^[m]) s).direction := by
  have hout := (hreal _ _).mpr
    (((GeneratedSectionPresentations.presentations_realize compact Index) _ _).mp
      (actual_output_at_each_event compact Index hs m))
  rw [P.successor_of_output hout]
  exact transverse_at_each_event compact Index hs m

end Drk.FPL.RecursivePhaseReconstruction

-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
