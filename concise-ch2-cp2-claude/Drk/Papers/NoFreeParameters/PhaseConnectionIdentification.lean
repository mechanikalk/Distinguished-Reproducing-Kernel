import Drk.Papers.NoFreeParameters.PresentationScalarIdentification
import Drk.Papers.NoFreeParameters.QuaternionicProducedPhaseConnection

/-!
Identify the candidate quarter-phase response from two calculated scalar
presentation comparisons. One comparison identifies the original output;
the other identifies the output at the actual anchor-fixing quarter input.
The same continuous candidate decoder is used at both limits. The actual
produced-content transport calculation then supplies its weight i and its
nonzero value, rather than assuming a candidate character with that weight.

Realizes supplies the limits of the candidate's OWN family. It does not
supply either comparison with the actual generated family. Likewise, binding
the second output to a candidate operator requires its actual action equation;
it does not follow from kernel preservation alone. No spatial derivative is
interchanged with an abstract limit, and no global character or invariant
primitive line is inferred from this single nonzero quarter response.
-/

noncomputable section
namespace Drk.FPL.PhaseConnectionIdentification

open Filter Topology Drk.DRK
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualBoundaryMarker
open ActualSuccessorCovariance ProducedPhaseReconstruction
open ProducedPhaseCharacter ProducedPhaseFiberTransport
open ActualPhaseCharacter QuaternionicPhaseEmbedding
open QuaternionicProducedPhaseConnection PresentationScalarIdentification

/-- Two calculated scalar-stage comparisons identify the same candidate
decoder before and after the actual quarter input. Their limit values have
the actual nontrivial weight, with nonvanishing supplied by admission. -/
-- Review role: MAIN | PhaseConnectionIdentification.quarter_weight_of_candidate_limits
theorem quarter_weight_of_candidate_limits
    {compact : Bool} {Index T Y I : Type*} [TopologicalSpace Y]
    (B : Analytic.Presentations T Y I) (l : Filter I) [NeBot l]
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {t₀ t₁ : T} {y₀ y₁ : Y}
    (hy₀ : B.StableAt l t₀ y₀) (hy₁ : B.StableAt l t₁ y₁)
    (d : Y → ℂ) (hd₀ : ContinuousAt d y₀) (hd₁ : ContinuousAt d y₁)
    (p₀ : I → GeneratedSectionPresentations.Presentation (enrich s))
    (p₁ : I → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index (axisEmbedding iCircle) s)))
    (q₀ : B.presentation t₀) (q₁ : B.presentation t₁)
    (hstage₀ : ∀ᶠ j in l, finitePhase s (p₀ j) = d (B.value t₀ q₀ j))
    (hstage₁ : ∀ᶠ j in l,
      finitePhase (transportState compact Index (axisEmbedding iCircle) s) (p₁ j) =
        d (B.value t₁ q₁ j)) :
    d y₁ = Complex.I * d y₀ ∧ d y₀ ≠ 0 := by
  have h₀ := (actual_phase_factorization_of_candidate_limit B l s hy₀ d hd₀
    p₀ q₀ hstage₀).1
  have h₁ := (actual_phase_factorization_of_candidate_limit B l
    (transportState compact Index (axisEmbedding iCircle) s) hy₁ d hd₁
    p₁ q₁ hstage₁).1
  refine ⟨?_, ?_⟩
  · rw [← h₁, ← h₀]
    simpa only [iCircle_coe] using decoded_axis_weight iCircle hs
  · rw [← h₀]
    exact decodedPhase_nonzero hs

/-- Candidate realization supplies both actual output limits. The cross-family
scalar comparisons remain calculated premises and are not consequences of
Realizes. Both outputs use the same candidate scalar decoder. -/
-- Review role: MAIN | PhaseConnectionIdentification.quarter_weight_of_candidate_realizes
theorem quarter_weight_of_candidate_realizes
    {compact : Bool} {Index K T I : Type*} [Zero K] [TopologicalSpace (K × T)]
    (B : Analytic.Presentations T (K × T) I) (l : Filter I) [NeBot l]
    (Q : ClosureProposal K T) (hQ : Analytic.Realizes B l Q)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {t₀ t₁ : T} {y₀ y₁ : K × T}
    (hy₀ : Q.action t₀ = some y₀) (hy₁ : Q.action t₁ = some y₁)
    (d : K × T → ℂ) (hd₀ : ContinuousAt d y₀) (hd₁ : ContinuousAt d y₁)
    (p₀ : I → GeneratedSectionPresentations.Presentation (enrich s))
    (p₁ : I → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index (axisEmbedding iCircle) s)))
    (q₀ : B.presentation t₀) (q₁ : B.presentation t₁)
    (hstage₀ : ∀ᶠ j in l, finitePhase s (p₀ j) = d (B.value t₀ q₀ j))
    (hstage₁ : ∀ᶠ j in l,
      finitePhase (transportState compact Index (axisEmbedding iCircle) s) (p₁ j) =
        d (B.value t₁ q₁ j)) :
    d y₁ = Complex.I * d y₀ ∧ d y₀ ≠ 0 := by
  exact quarter_weight_of_candidate_limits B l hs ((hQ _ _).mp hy₀)
    ((hQ _ _).mp hy₁) d hd₀ hd₁ p₀ p₁ q₀ q₁ hstage₀ hstage₁

/-- Bind a candidate operator to the identified quarter response through its
actual output equation. The scalar law concerns this same operator and this
same decoder; no abstract kernel lift is silently substituted for it. -/
-- Review role: BRIDGE | PhaseConnectionIdentification.quarter_weight_of_identified_transport
theorem quarter_weight_of_identified_transport
    {compact : Bool} {Index K T I : Type*} [Zero K] [TopologicalSpace (K × T)]
    (B : Analytic.Presentations T (K × T) I) (l : Filter I) [NeBot l]
    (Q : ClosureProposal K T) (hQ : Analytic.Realizes B l Q)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {t₀ t₁ : T} {y : K × T} (Uᵢ : K × T → K × T)
    (hy₀ : Q.action t₀ = some y) (hy₁ : Q.action t₁ = some (Uᵢ y))
    (d : K × T → ℂ) (hd₀ : ContinuousAt d y) (hd₁ : ContinuousAt d (Uᵢ y))
    (p₀ : I → GeneratedSectionPresentations.Presentation (enrich s))
    (p₁ : I → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index (axisEmbedding iCircle) s)))
    (q₀ : B.presentation t₀) (q₁ : B.presentation t₁)
    (hstage₀ : ∀ᶠ j in l, finitePhase s (p₀ j) = d (B.value t₀ q₀ j))
    (hstage₁ : ∀ᶠ j in l,
      finitePhase (transportState compact Index (axisEmbedding iCircle) s) (p₁ j) =
        d (B.value t₁ q₁ j)) :
    d (Uᵢ y) = Complex.I * d y ∧ d y ≠ 0 := by
  exact quarter_weight_of_candidate_realizes B l Q hQ hs hy₀ hy₁ d hd₀ hd₁
    p₀ p₁ q₀ q₁ hstage₀ hstage₁

/-- For the already generated family, the presentation identification is
available directly. The same realized successor decoder has the quarter law
without new comparison premises or continuity of the spatial decoder. -/
-- Review role: MAIN | PhaseConnectionIdentification.realized_quarter_phase
theorem realized_quarter_phase
    {compact : Bool} {Index : Type*}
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
        ((P.successor (enrich s)).content none : Section) ∧
    phaseFromProduced s.direction (1 / 2 : ℂ)
      ((P.successor (enrich s)).content none : Section) ≠ 0 := by
  rw [realized_decoded_phase P hreal hs]
  refine ⟨?_, decodedPhase_nonzero hs⟩
  simpa only [character_axisEmbedding, iCircle_coe] using
    realized_decoded_phase_transport P hreal (axisEmbedding iCircle) hs

end Drk.FPL.PhaseConnectionIdentification
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
