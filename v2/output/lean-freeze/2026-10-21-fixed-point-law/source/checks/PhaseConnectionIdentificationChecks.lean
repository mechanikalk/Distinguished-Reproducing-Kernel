import Drk.Papers.NoFreeParameters.PhaseConnectionIdentification
import Drk.Papers.NoFreeParameters.CandidateEventPhase

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Drk.DRK
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualBoundaryMarker
open ProducedPhaseCharacter ProducedPhaseFiberTransport ProducedPhaseReconstruction
open ActualSuccessorCovariance ActualPhaseCharacter QuaternionicProducedPhaseConnection
open QuaternionicPhaseEmbedding (iCircle iCircle_coe)
open PhaseConnectionIdentification

private def observationPresentations
    {E : Type*} [AddCommGroup E] [Module ℝ E] {compact : Bool} {Index : Type*}
    (phi : Vec ≃ₗ[ℝ] E) : Analytic.Presentations (State compact Index) (E × E) ℕ where
  presentation _ := PUnit
  nonempty _ := inferInstance
  value s _ _ := CandidateEventPhase.observe phi s

private theorem observation_stable
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace (E × E)]
    {compact : Bool} {Index : Type*} (phi : Vec ≃ₗ[ℝ] E) (s : State compact Index) :
    (observationPresentations phi).StableAt atTop s (CandidateEventPhase.observe phi s) := by
  intro _
  exact tendsto_const_nhds

-- Both scalar stage comparisons are actually calculated from literal event
-- pairs. The candidate decoder is continuous on the finite real chart;
-- no continuity of a raw section derivative readout is used.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (phi : Vec ≃ₗ[ℝ] E) {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (p₀ : ℕ → GeneratedSectionPresentations.Presentation (enrich s))
    (p₁ : ℕ → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index (axisEmbedding iCircle) s))) :
    CandidateEventPhase.decode phi
        (CandidateEventPhase.observe phi (transportState compact Index (axisEmbedding iCircle) s)) =
      Complex.I * CandidateEventPhase.decode phi (CandidateEventPhase.observe phi s) ∧
    CandidateEventPhase.decode phi (CandidateEventPhase.observe phi s) ≠ 0 := by
  apply quarter_weight_of_candidate_limits (observationPresentations phi) atTop hs
    (observation_stable phi s)
    (observation_stable phi (transportState compact Index (axisEmbedding iCircle) s))
    (CandidateEventPhase.decode phi)
    (CandidateEventPhase.decode_continuous phi).continuousAt
    (CandidateEventPhase.decode_continuous phi).continuousAt p₀ p₁ PUnit.unit PUnit.unit
  · exact Eventually.of_forall (fun j => by
      change finitePhase s (p₀ j) =
        CandidateEventPhase.decode phi (CandidateEventPhase.observe phi s)
      rw [finitePhase_eq_decoded, CandidateEventPhase.phase_factorization phi])
  · exact Eventually.of_forall (fun j => by
      change finitePhase _ (p₁ j) = CandidateEventPhase.decode phi (CandidateEventPhase.observe phi _)
      rw [finitePhase_eq_decoded, CandidateEventPhase.phase_factorization phi])

-- Arbitrary allowed exact expansions already supply the same quarter law
-- before a limit, for the same full transported input.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (p₀ : GeneratedSectionPresentations.Presentation (enrich s))
    (p₁ : GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index (axisEmbedding iCircle) s))) :
    finitePhase (transportState compact Index (axisEmbedding iCircle) s) p₁ =
      Complex.I * finitePhase s p₀ := by
  rw [finitePhase_eq_decoded, finitePhase_eq_decoded]
  simpa only [iCircle_coe] using decoded_axis_weight iCircle hs

-- A proposal realizing the exact same generated family inherits the phase
-- law directly at its literal produced-section readout.
example {compact : Bool} {Index : Type*}
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]
    (P : ClosureProposal Kernel (State compact (Option Index)))
    (hreal : Analytic.Realizes
      (GeneratedSectionPresentations.presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    phaseFromProduced (transportState compact Index (axisEmbedding iCircle) s).direction
      (1 / 2 : ℂ)
      ((P.successor (enrich (transportState compact Index (axisEmbedding iCircle) s))).content
        none : Section) =
      Complex.I * phaseFromProduced s.direction (1 / 2 : ℂ)
        ((P.successor (enrich s)).content none : Section) :=
  (realized_quarter_phase P hreal hs).1

-- Dropping the transported-stage comparison cannot be repaired by choosing
-- the identity on candidate output data: its unchanged scalar is not the
-- actual quarter phase. This is an interface diagnostic, not a proposed
-- alternative DRK realization.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    decodedPhase s ≠ decodedPhase (transportState compact Index (axisEmbedding iCircle) s) := by
  intro h
  rw [decoded_axis_weight iCircle hs, iCircle_coe] at h
  have hi : (1 : ℂ) = Complex.I := mul_right_cancel₀ (decodedPhase_nonzero hs) (by simpa using h)
  have him := congrArg Complex.im hi
  norm_num at him

#print axioms quarter_weight_of_candidate_limits
#print axioms quarter_weight_of_candidate_realizes
#print axioms quarter_weight_of_identified_transport
#print axioms realized_quarter_phase
