import Drk.Papers.NoFreeParameters.ProducedPhaseFactorization

set_option backward.isDefEq.respectTransparency false
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedPhaseReconstruction ProducedPhaseCharacter ProducedPhaseFactorization
open ActualBoundaryMarker KernelJetCarrier
open ActualSuccessorCovariance KernelSectionTransport

-- Both signed degree-three kernels recover the phase from literal half-radius
-- source and produced sections, without a phase field in the decoder.
example (compact : Bool) (δ : ℂ) :
    decode (kernelSection compact 3 ((1 / 2 : ℂ) • (![1, 0] : Vec)),
      kernelSection compact 3 ((1 / 2 : ℂ) • (![0, -δ] : Vec))) = δ := by
  unfold decode
  rw [directionFromSection_kernelSection compact _ (by norm_num)]
  unfold phaseFromProduced
  rw [directionFromSection_kernelSection compact _ (by norm_num)]
  simp [columns, Matrix.det_fin_two]

-- The observation map genuinely factors the actual admitted scalar phase.
example (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1) :
    decode (eventData (PhaseSectionCalculation.phaseAxisCandidate compact Unit δ
      (fun _ => (1 / 2 : ℂ)))) = δ := by
  exact reconstructed_phase_eq
    (PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit δ hδ
      (fun _ => (1 / 2 : ℂ)))

-- Equality is calculated for every allowed expansion of the complete input.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (p : GeneratedSectionPresentations.Presentation (enrich s)) :
    decode (finiteEventData s p) = s.phase := by
  rw [finite_events_eq]
  exact reconstructed_phase_eq hs

-- The diagnostic uses two valid states of the actual construction in each
-- branch. It does not replace the full rule by reduced algebraic conditions.
example :
    (¬ ∃ d : Section → ℂ, ∀ s : State false Unit,
      GluedAdmitted false Unit s → d (eventData s).2 = decodedPhase s) ∧
    (¬ ∃ d : Section → ℂ, ∀ s : State true Unit,
      GluedAdmitted true Unit s → d (eventData s).2 = decodedPhase s) :=
  ⟨no_phase_decoder_from_output_marker false, no_phase_decoder_from_output_marker true⟩

-- Transport of the two observed functions is tied to the same full unitary
-- input action, including the actual produced marker.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : ActualPhaseCharacter.TransportGroup) :
    eventData (transportState compact Index U s) =
      (pullback U (eventData s).1, pullback U (eventData s).2) :=
  eventData_transport U U.property.1 hs

-- Determinant-one transport fixes the decoded scalar without requiring the
-- observed section pair itself to be fixed.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : ActualPhaseCharacter.TransportGroup)
    (hdet : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    decode (pullback U (eventData s).1, pullback U (eventData s).2) = s.phase := by
  rw [decode_transport_on_eventData U U.property.1 hs, hdet, one_mul,
    reconstructed_phase_eq hs]

#print axioms source_marker_direction
#print axioms phase_factors_through_events
#print axioms eventData_transport
#print axioms decode_transport_on_eventData
#print axioms reconstructed_phase_eq
#print axioms finite_events_eq
#print axioms finite_phase_factorization
#print axioms realized_phase_factorization
#print axioms event_data_equality_forces_phase
#print axioms no_phase_decoder_from_output_marker
