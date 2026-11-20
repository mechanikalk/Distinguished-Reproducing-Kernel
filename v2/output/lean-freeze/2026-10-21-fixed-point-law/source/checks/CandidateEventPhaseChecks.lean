import Drk.Papers.NoFreeParameters.CandidateEventPhase

set_option backward.isDefEq.respectTransparency false
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedPhaseCharacter ProducedPhaseReconstruction CandidateEventPhase
open ActualSuccessorCovariance KernelJetCarrier

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

-- The candidate decoder uses both labels in the same inverse real chart.
-- No complex scalar structure on E is supplied.
example (phi : Vec ≃ₗ[ℝ] E) (δ : ℂ) :
    CandidateEventPhase.decode phi
      (phi (![1, 0] : Vec), phi (![0, -δ] : Vec)) = δ := by
  simp [CandidateEventPhase.decode, columns, Matrix.det_fin_two]

-- These labels are obtained from the literal two actual marker sections.
example (phi : Vec ≃ₗ[ℝ] E) (compact : Bool) (δ : ℂ) :
    observe phi (PhaseSectionCalculation.phaseAxisCandidate compact Unit δ
      (fun _ => (1 / 2 : ℂ))) =
      (phi (![1, 0] : Vec), phi (![0, -δ] : Vec)) := by
  rw [observe_eq_anchors]
  have h := PhaseSectionCalculation.phaseAxisCandidate_successor_direction
    compact Unit δ (fun _ => (1 / 2 : ℂ))
  change (phi (![1, 0] : Vec), phi _) = _
  rw [ProducedBoundaryResponse.producedAnchor, h]

-- The resulting factorization recovers every admitted axis phase, including
-- arbitrary extra indexed marker coefficients in the original state.
example (phi : Vec ≃ₗ[ℝ] E) (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1) :
    CandidateEventPhase.decode phi
      (observe phi (PhaseSectionCalculation.phaseAxisCandidate compact Unit δ
        (fun _ => (1 / 2 : ℂ)))) = δ := by
  rw [← phase_factorization]
  exact decodedPhase_eq
    (PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit δ hδ
      (fun _ => (1 / 2 : ℂ)))

-- The identity candidate genuinely supplies every premise of the new lift
-- theorem. Its scalar is reconstructed from event observations.
example (compact : Bool) (Index : Type*) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      M.conjTranspose * M = 1 ∧
      ∀ s : State compact Index, GluedAdmitted compact Index s →
        CandidateEventPhase.decode (LinearEquiv.refl ℝ Vec)
          (observe (LinearEquiv.refl ℝ Vec) s) = M.det * decodedPhase s := by
  obtain ⟨M, hM, _⟩ := exists_unique_lift_with_event_transport compact Index
    (LinearEquiv.refl ℝ Vec) (kernel compact 3)
    (fun _ _ => rfl) (LinearEquiv.refl ℝ Vec) (fun _ _ => rfl)
  refine ⟨M, hM.1, ?_⟩
  intro s hs
  simpa using (hM.2.2 s hs).2

#print axioms observe_eq_anchors
#print axioms phase_factorization
#print axioms decoded_observation_nonzero
#print axioms exists_unique_lift_with_event_transport
#print axioms decode_continuous
