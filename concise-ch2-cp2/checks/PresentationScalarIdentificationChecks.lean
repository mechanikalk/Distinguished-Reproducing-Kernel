import Drk.Papers.NoFreeParameters.PresentationScalarIdentification
import Drk.Papers.NoFreeParameters.CandidateEventPhase

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Drk.DRK
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualBoundaryMarker
open ProducedPhaseCharacter ProducedPhaseFiberTransport ProducedPhaseFactorization
open PresentationScalarIdentification

private def constantPresentations {Y : Type*} (y : Y) :
    Analytic.Presentations Unit Y ℕ where
  presentation _ := Unit
  nonempty _ := inferInstance
  value _ _ _ := y

private theorem constant_stable {Y : Type*} [TopologicalSpace Y] (y : Y) :
    (constantPresentations y).StableAt atTop () y := by
  intro _
  exact tendsto_const_nhds

-- Two different output types have the same scalar limit only after their
-- continuous readouts are compared on the actual finite values.
example (c : ℂ) : (id : ℂ → ℂ) c = (Prod.fst : ℂ × ℝ → ℂ) (c, 7) := by
  exact scalar_readouts_eq_of_stableAt
    (constantPresentations c) (constantPresentations (c, (7 : ℝ))) atTop
    (constant_stable c) (constant_stable (c, (7 : ℝ)))
    id Prod.fst continuousAt_id continuous_fst.continuousAt () ()
    (Eventually.of_forall (fun _ => rfl))

-- The actual phase factorization can be identified with a scalar on a
-- different candidate output type, without differentiating any limit.
example {compact : Bool} {Index : Type*} (s : State compact Index)
    (p : ℕ → GeneratedSectionPresentations.Presentation (enrich s)) :
    decodedPhase s = (Prod.fst : ℂ × ℝ → ℂ) (decodedPhase s, 42) ∧
      decode (eventData s) = (Prod.fst : ℂ × ℝ → ℂ) (decodedPhase s, 42) := by
  apply actual_phase_factorization_of_candidate_limit
    (constantPresentations (decodedPhase s, (42 : ℝ))) atTop s
    (constant_stable (decodedPhase s, (42 : ℝ))) Prod.fst
    continuous_fst.continuousAt p ()
  exact Eventually.of_forall (fun j => finitePhase_eq_decoded s (p j))

-- The identified candidate scalar inherits the actual nonzero readout.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (p : ℕ → GeneratedSectionPresentations.Presentation (enrich s)) :
    (Prod.fst : ℂ × ℝ → ℂ) (decodedPhase s, 42) ≠ 0 := by
  apply candidate_scalar_nonzero
    (constantPresentations (decodedPhase s, (42 : ℝ))) atTop hs
    (constant_stable (decodedPhase s, (42 : ℝ))) Prod.fst
    continuous_fst.continuousAt p ()
  exact Eventually.of_forall (fun j => finitePhase_eq_decoded s (p j))

-- Convergence and readout continuity alone do not compare scalar values.
-- This is a diagnostic of the abstract limit interface, not an alternative
-- full reproductive candidate.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    (constantPresentations (0 : ℂ)).StableAt atTop () 0 ∧
      ContinuousAt (id : ℂ → ℂ) 0 ∧ decodedPhase s ≠ (id : ℂ → ℂ) 0 :=
  ⟨constant_stable 0, continuousAt_id, decodedPhase_nonzero hs⟩

-- A geometrically decoded event pair supplies the candidate scalar and its
-- continuity without copying a phase field. The finite comparison is the
-- calculated actual factorization, not a separate compatibility premise.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (phi : Vec ≃ₗ[ℝ] E) {compact : Bool} {Index : Type*}
    (s : State compact Index)
    (p : ℕ → GeneratedSectionPresentations.Presentation (enrich s)) :
    decodedPhase s = CandidateEventPhase.decode phi (CandidateEventPhase.observe phi s) := by
  have h := actual_phase_factorization_of_candidate_limit
    (constantPresentations (CandidateEventPhase.observe phi s)) atTop s
    (constant_stable (CandidateEventPhase.observe phi s))
    (CandidateEventPhase.decode phi) (CandidateEventPhase.decode_continuous phi).continuousAt
    p () (Eventually.of_forall (fun j => by
      change finitePhase s (p j) = CandidateEventPhase.decode phi (CandidateEventPhase.observe phi s)
      rw [finitePhase_eq_decoded, CandidateEventPhase.phase_factorization phi]))
  exact h.1

#print axioms scalar_readouts_eq_of_stableAt
#print axioms scalar_readouts_eq_of_realizes
#print axioms actual_phase_factorization_of_candidate_limit
#print axioms actual_phase_factorization_of_candidate_realizes
#print axioms candidate_scalar_nonzero
