import Drk.Papers.NoFreeParameters.ProducedPhaseFactorization

/-!
Identify scalar readouts across distinct presentation output types by their
calculated finite values. Continuity at the actual limits and a common
nontrivial filter transfer an eventual scalar equality; convergence does not
manufacture that equality or a candidate decoder.

For the actual generated construction every finite phase value is already
the calculated decoded phase. Thus only the candidate scalar readout needs
continuity to identify its limit with the actual phase and with the actual
consecutive-event section decoder. No continuity of a spatial derivative
decoder in pointwise section topology is asserted or used. The same candidate
decoder, presentation, and output appear throughout each statement.
-/

noncomputable section
namespace Drk.FPL.PresentationScalarIdentification

open Filter Topology Drk.DRK

/-- Distinct presentation spaces can be compared at their scalar readouts.
Only a calculated eventual equality on the common nontrivial filter is
passed through continuity; no identification of whole outputs is required. -/
-- Review role: BRIDGE | PresentationScalarIdentification.scalar_readouts_eq_of_stableAt
theorem scalar_readouts_eq_of_stableAt
    {S T Y Z I : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Analytic.Presentations S Y I) (B : Analytic.Presentations T Z I)
    (l : Filter I) [NeBot l] {s : S} {t : T} {y : Y} {z : Z}
    (hy : A.StableAt l s y) (hz : B.StableAt l t z)
    (f : Y → ℂ) (g : Z → ℂ) (hf : ContinuousAt f y) (hg : ContinuousAt g z)
    (p : A.presentation s) (q : B.presentation t)
    (hstage : ∀ᶠ j in l, f (A.value s p j) = g (B.value t q j)) : f y = g z := by
  exact tendsto_nhds_unique ((hf.tendsto.comp (hy p)).congr' hstage)
    (hg.tendsto.comp (hz q))

/-- The same scalar identification applies to actual outputs of two
different realizing proposals and output types. Realizes supplies only
the two limits; the evaluated scalar comparison remains explicit. -/
-- Review role: BRIDGE | PresentationScalarIdentification.scalar_readouts_eq_of_realizes
theorem scalar_readouts_eq_of_realizes
    {K L S T I : Type*} [Zero K] [Zero L]
    [TopologicalSpace (K × S)] [TopologicalSpace (L × T)]
    (A : Analytic.Presentations S (K × S) I)
    (B : Analytic.Presentations T (L × T) I)
    (l : Filter I) [NeBot l] (P : ClosureProposal K S) (Q : ClosureProposal L T)
    (hP : Analytic.Realizes A l P) (hQ : Analytic.Realizes B l Q)
    {s : S} {t : T} {y : K × S} {z : L × T}
    (hy : P.action s = some y) (hz : Q.action t = some z)
    (f : K × S → ℂ) (g : L × T → ℂ)
    (hf : ContinuousAt f y) (hg : ContinuousAt g z)
    (p : A.presentation s) (q : B.presentation t)
    (hstage : ∀ᶠ j in l, f (A.value s p j) = g (B.value t q j)) : f y = g z := by
  exact scalar_readouts_eq_of_stableAt A B l ((hP _ _).mp hy) ((hQ _ _).mp hz)
    f g hf hg p q hstage

open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualBoundaryMarker
open ProducedPhaseCharacter ProducedPhaseFiberTransport ProducedPhaseFactorization

/-- The actual finite phase sequence has its value calculated before any
limit. Matching a candidate scalar stage to that value identifies its
continuous limit and the explicitly constructed event-pair factorization.
The actual spatial derivative decoder is never assumed continuous. -/
-- Review role: MAIN | PresentationScalarIdentification.actual_phase_factorization_of_candidate_limit
theorem actual_phase_factorization_of_candidate_limit
    {compact : Bool} {Index T Y I : Type*} [TopologicalSpace Y]
    (B : Analytic.Presentations T Y I) (l : Filter I) [NeBot l]
    (s : State compact Index) {t : T} {y : Y}
    (hy : B.StableAt l t y) (d : Y → ℂ) (hd : ContinuousAt d y)
    (p : I → GeneratedSectionPresentations.Presentation (enrich s))
    (q : B.presentation t)
    (hstage : ∀ᶠ j in l, finitePhase s (p j) = d (B.value t q j)) :
    decodedPhase s = d y ∧ decode (eventData s) = d y := by
  have hfinite : Tendsto (fun j => finitePhase s (p j)) l (𝓝 (decodedPhase s)) := by
    simpa only [finitePhase_eq_decoded] using
      (tendsto_const_nhds : Tendsto (fun _ : I => decodedPhase s) l (𝓝 (decodedPhase s)))
  have hscalar := tendsto_nhds_unique (hfinite.congr' hstage) (hd.tendsto.comp (hy q))
  refine ⟨hscalar, ?_⟩
  rw [← phase_factors_through_events]
  exact hscalar

/-- A candidate's own realizing proposal supplies the target limit. Its
output scalar agrees with the actual phase only after the SAME calculated
finite scalar identity is provided. No equality of whole state types occurs. -/
-- Review role: MAIN | PresentationScalarIdentification.actual_phase_factorization_of_candidate_realizes
theorem actual_phase_factorization_of_candidate_realizes
    {compact : Bool} {Index K T I : Type*} [Zero K] [TopologicalSpace (K × T)]
    (B : Analytic.Presentations T (K × T) I) (l : Filter I) [NeBot l]
    (Q : ClosureProposal K T) (hQ : Analytic.Realizes B l Q)
    (s : State compact Index) {t : T} {y : K × T}
    (hy : Q.action t = some y) (d : K × T → ℂ) (hd : ContinuousAt d y)
    (p : I → GeneratedSectionPresentations.Presentation (enrich s))
    (q : B.presentation t)
    (hstage : ∀ᶠ j in l, finitePhase s (p j) = d (B.value t q j)) :
    decodedPhase s = d y ∧ decode (eventData s) = d y := by
  exact actual_phase_factorization_of_candidate_limit B l s ((hQ _ _).mp hy)
    d hd p q hstage

/-- Admission supplies a nonzero actual phase; a matched candidate scalar
limit therefore cannot collapse it to zero. This conclusion concerns that
same scalar, not a new primitive bracket or contact-line identification. -/
-- Review role: BRIDGE | PresentationScalarIdentification.candidate_scalar_nonzero
theorem candidate_scalar_nonzero
    {compact : Bool} {Index T Y I : Type*} [TopologicalSpace Y]
    (B : Analytic.Presentations T Y I) (l : Filter I) [NeBot l]
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {t : T} {y : Y} (hy : B.StableAt l t y) (d : Y → ℂ) (hd : ContinuousAt d y)
    (p : I → GeneratedSectionPresentations.Presentation (enrich s))
    (q : B.presentation t)
    (hstage : ∀ᶠ j in l, finitePhase s (p j) = d (B.value t q j)) : d y ≠ 0 := by
  rw [← (actual_phase_factorization_of_candidate_limit B l s hy d hd p q hstage).1]
  exact decodedPhase_nonzero hs

end Drk.FPL.PresentationScalarIdentification
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
