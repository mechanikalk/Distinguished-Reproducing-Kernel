import Drk.Papers.NoFreeParameters.ProducedPhaseFiberTransport
import Drk.Papers.NoFreeParameters.ActualBoundaryScalarReadout

/-!
Construct the scalar phase factorization from observable consecutive-event
content. The observation contains the retained half-anchor section and the
literal produced half-anchor section. The decoder recovers the entering
anchor from the first section's spatial derivatives, then uses the signed
cross determinant with the second decoded section. It does not copy either
state's phase coordinate and does not assume a factorization equation.

The same observation and scalar identity are obtained from every allowed
finite generated presentation and every realization of that SAME family.
Both observed section functions transport by the SAME unitary pullback, and
their decoder has the calculated determinant multiplier under that transport.
This is a calculated complex CH2/CP2 observable; no H/O contact identification
is supplied. An explicit actual-model diagnostic shows why retaining the
entering marker is necessary: the produced marker alone does not determine
the phase for all admitted inputs.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ProducedPhaseFactorization

open Matrix Filter GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ActualBoundaryMarker ProducedPhaseReconstruction ProducedPhaseCharacter
open ProducedPhaseFiberTransport ActualSuccessorCovariance
open KernelJetCarrier KernelSectionTransport

variable {compact : Bool} {Index : Type*}

/-- Only two literal section functions are retained in this observation. -/
-- Review role: SUPPORT | ProducedPhaseFactorization.EventData
abbrev EventData := Section × Section

/-- Observe the source marker and its actual produced section without reading
the carried phase coordinate. -/
-- Review role: SUPPORT | ProducedPhaseFactorization.eventData
def eventData (s : State compact Index) : EventData :=
  (((enrich s).content none : Section),
    (((gluedProposal compact (Option Index)).successor (enrich s)).content none : Section))

/-- Recover the anchor from the first section, then calculate the signed
cross-event determinant using the second section at the same known radius. -/
-- Review role: SUPPORT | ProducedPhaseFactorization.decode
def decode (data : EventData) : ℂ :=
  phaseFromProduced (directionFromSection (1 / 2 : ℂ) data.1) (1 / 2 : ℂ) data.2

/-- Observe the same two sections at an exact finite evaluated presentation. -/
-- Review role: SUPPORT | ProducedPhaseFactorization.finiteEventData
def finiteEventData (s : State compact Index)
    (p : GeneratedSectionPresentations.Presentation (enrich s)) : EventData :=
  (((enrich s).content none : Section),
    ((GeneratedSectionPresentations.value (enrich s) p).2.content none : Section))

/-- The retained section itself reconstructs the entering anchor. Only the
known nonzero marker radius is undone; the kernel is not rescaled. -/
-- Review role: BRIDGE | ProducedPhaseFactorization.source_marker_direction
theorem source_marker_direction (s : State compact Index) :
    directionFromSection (1 / 2 : ℂ) ((enrich s).content none : Section) = s.direction := by
  exact directionFromSection_kernelSection compact s.direction (by norm_num)

/-- The actual scalar phase factors through the two observable section
functions, with both the observation and decoder explicitly constructed. -/
-- Review role: MAIN | ProducedPhaseFactorization.phase_factors_through_events
theorem phase_factors_through_events (s : State compact Index) :
    decodedPhase s = decode (eventData s) := by
  unfold decode eventData
  rw [source_marker_direction]
  rfl

/-- The same unitary that transports the complete input transports BOTH
observed section functions. The produced marker uses the covariance of the
same actual successor, not an independently chosen target action. -/
-- Review role: MAIN | ProducedPhaseFactorization.eventData_transport
theorem eventData_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    eventData (transportState compact Index U s) =
      (pullback U (eventData s).1, pullback U (eventData s).2) := by
  apply Prod.ext
  · change kernelSection compact 3 ((1 / 2 : ℂ) • U.mulVec s.direction) =
      pullback U (kernelSection compact 3 ((1 / 2 : ℂ) • s.direction))
    rw [pullback_section, Matrix.mulVec_smul]
  · change (((gluedProposal compact (Option Index)).successor
        (enrich (transportState compact Index U s))).content none : Section) =
      pullback U
        (((gluedProposal compact (Option Index)).successor (enrich s)).content none : Section)
    rw [produced_content, produced_content,
      ActualBoundaryScalarReadout.producedAnchor_transport U hU hs,
      pullback_section, Matrix.mulVec_smul]

/-- The constructed scalar decoder intertwines the same section-pair action
with its determinant character on actual observed events. No independent
scalar covariance or carrier-map equation is assumed. -/
-- Review role: MAIN | ProducedPhaseFactorization.decode_transport_on_eventData
theorem decode_transport_on_eventData (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    decode (pullback U (eventData s).1, pullback U (eventData s).2) =
      U.det * decode (eventData s) := by
  rw [← eventData_transport U hU hs, ← phase_factors_through_events,
    decodedPhase_transport U hU hs, phase_factors_through_events]

/-- Admission and the actual produced-section calculation identify the
constructed decoder with the nonzero carried frame determinant. -/
-- Review role: MAIN | ProducedPhaseFactorization.reconstructed_phase_eq
theorem reconstructed_phase_eq {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : decode (eventData s) = s.phase := by
  rw [← phase_factors_through_events, decodedPhase_eq hs]

/-- Every exact finite expansion yields the very same observable pair. -/
-- Review role: BRIDGE | ProducedPhaseFactorization.finite_events_eq
theorem finite_events_eq (s : State compact Index)
    (p : GeneratedSectionPresentations.Presentation (enrich s)) :
    finiteEventData s p = eventData s := by
  rw [finiteEventData, GeneratedSectionPresentations.value_eq_actual_output]
  rfl

/-- The finite scalar value is decoded from its actual evaluated event data;
neither equality of phases nor whole states is assumed. -/
-- Review role: MAIN | ProducedPhaseFactorization.finite_phase_factorization
theorem finite_phase_factorization (s : State compact Index)
    (p : GeneratedSectionPresentations.Presentation (enrich s)) :
    finitePhase s p = decode (finiteEventData s p) := by
  rw [finitePhase_eq_decoded, finite_events_eq, phase_factors_through_events]

/-- The same generated presentation limits provide the same scalar
factorization for any realizing proposal. The section functions are
identified before spatial derivatives are decoded. -/
-- Review role: MAIN | ProducedPhaseFactorization.realized_phase_factorization
theorem realized_phase_factorization
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]
    (P : DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : DRK.Analytic.Realizes
      (GeneratedSectionPresentations.presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    decodedPhase s = decode (((enrich s).content none : Section),
      ((P.successor (enrich s)).content none : Section)) := by
  unfold decode
  rw [source_marker_direction, realized_decoded_phase P hreal hs]

/-- Equal observed source/produced section pairs force equal phase readouts,
even when other fields or indexed contents of the states differ. -/
-- Review role: BRIDGE | ProducedPhaseFactorization.event_data_equality_forces_phase
theorem event_data_equality_forces_phase {s t : State compact Index}
    (h : eventData s = eventData t) : decodedPhase s = decodedPhase t := by
  rw [phase_factors_through_events s, phase_factors_through_events t, h]

/-- In the actual admitted construction the produced marker alone cannot
recover every input phase: reflecting the entering anchor reverses the phase
while fixing the produced anchor and its marker. This diagnoses insufficient
observation data, not failure of the full reproductive construction. -/
-- Review role: MAIN | ProducedPhaseFactorization.no_phase_decoder_from_output_marker
theorem no_phase_decoder_from_output_marker (compact : Bool) :
    ¬ ∃ d : Section → ℂ, ∀ s : State compact Unit,
      GluedAdmitted compact Unit s → d (eventData s).2 = decodedPhase s := by
  rintro ⟨d, hd⟩
  let s : State compact Unit :=
    PhaseSectionCalculation.phaseAxisCandidate compact Unit 1 (fun _ => (1 / 2 : ℂ))
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, 1]
  have hU : U.conjTranspose * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hs : GluedAdmitted compact Unit s :=
    PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit 1
      (by norm_num) (fun _ => (1 / 2 : ℂ))
  have ht := transportState_admitted compact Unit U hU hs
  have hq : ProducedBoundaryResponse.producedAnchor s = ![0, -1] :=
    PhaseSectionCalculation.phaseAxisCandidate_successor_direction compact Unit 1
      (fun _ => (1 / 2 : ℂ))
  have hfix : U.mulVec (ProducedBoundaryResponse.producedAnchor s) =
      ProducedBoundaryResponse.producedAnchor s := by
    rw [hq]
    ext i
    fin_cases i <;> norm_num [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmarker : (eventData (transportState compact Unit U s)).2 = (eventData s).2 := by
    change (((gluedProposal compact (Option Unit)).successor
      (enrich (transportState compact Unit U s))).content none : Section) =
      (((gluedProposal compact (Option Unit)).successor (enrich s)).content none : Section)
    rw [produced_content, produced_content,
      ActualBoundaryScalarReadout.producedAnchor_transport U hU hs, hfix]
  have heq := (hd (transportState compact Unit U s) ht).symm.trans
    ((congrArg d hmarker).trans (hd s hs))
  rw [decodedPhase_transport U hU hs, decodedPhase_eq hs] at heq
  norm_num [U, s, PhaseSectionCalculation.phaseAxisCandidate, Matrix.det_fin_two] at heq

end Drk.FPL.ProducedPhaseFactorization
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
