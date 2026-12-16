import Drk.Papers.NoFreeParameters.PresentationMultiplierIdentification
import Drk.Papers.NoFreeParameters.CandidateEventPhase

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Drk.DRK
open Drk.FPL PresentationMultiplierIdentification
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ActualBoundaryMarker ProducedPhaseCharacter ProducedPhaseFiberTransport

private def constantInputs (Y : Type*) : Analytic.Presentations Y Y ℕ where
  presentation _ := PUnit
  nonempty _ := inferInstance
  value y _ _ := y

private theorem constant_stable {Y : Type*} [TopologicalSpace Y] (y : Y) :
    (constantInputs Y).StableAt atTop y y := by
  intro _
  exact tendsto_const_nhds

-- The product is supplied at the finite evaluations; all four identified
-- stable readouts inherit it through the same scalar decoder.
example : (6 : ℂ) * 1 = 3 * 2 := by
  apply ratio_of_stable_readouts (constantInputs ℂ) atTop
    (constant_stable 1) (constant_stable 2) (constant_stable 3) (constant_stable 6)
    id continuousAt_id continuousAt_id continuousAt_id continuousAt_id
    PUnit.unit PUnit.unit PUnit.unit PUnit.unit
  exact Eventually.of_forall (fun _ => by
    change (6 : ℂ) * 1 = 3 * 2
    norm_num)

-- The second coordinate of V_j escapes with j. Only the first-coordinate
-- scalar is compared with the fixed U, so no whole-operator limit is hidden
-- in this transported scalar conclusion.
example (z : ℂ) (r : ℝ) :
    Tendsto (fun j : ℕ => (Prod.fst : ℂ × ℝ → ℂ) (Complex.I * z, (j : ℝ)))
      atTop (𝓝 (Complex.I * z)) := by
  apply transported_scalar_limit (constantInputs (ℂ × ℝ)) atTop
    (constant_stable (z, r)) PUnit.unit
    (fun j p => (Complex.I * p.1, (j : ℝ)))
    (fun p => (Complex.I * p.1, p.2))
    (((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousAt)
    Prod.fst continuous_fst.continuousAt
  exact Eventually.of_forall (fun _ => rfl)

-- The same noninjective decoder and varying transports supply both legs
-- of a four-readout product without requiring convergence of the ignored
-- coordinate or injectivity of the decoder.
example (x y : ℂ × ℝ) :
    (Complex.I * y.1) * x.1 = (Complex.I * x.1) * y.1 := by
  apply ratio_of_transported_readouts (constantInputs (ℂ × ℝ)) atTop
    (constant_stable x) (constant_stable y) PUnit.unit PUnit.unit
    (fun j p => (Complex.I * p.1, (j : ℝ)))
    (fun p => (Complex.I * p.1, p.2))
    (((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousAt)
    (((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousAt)
    Prod.fst continuous_fst.continuousAt continuous_fst.continuousAt
    continuous_fst.continuousAt continuous_fst.continuousAt
  · exact Eventually.of_forall (fun _ => rfl)
  · exact Eventually.of_forall (fun _ => rfl)
  · exact Eventually.of_forall (fun _ => by
      change (Complex.I * y.1) * x.1 = (Complex.I * x.1) * y.1
      ring)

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

private theorem observation_scalar_stage
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {compact : Bool} {Index : Type*} (phi : Vec ≃ₗ[ℝ] E) (s : State compact Index)
    (p : ℕ → GeneratedSectionPresentations.Presentation (enrich s)) :
    ∀ᶠ j in atTop, finitePhase s (p j) = CandidateEventPhase.decode phi
      ((observationPresentations phi).value s PUnit.unit j) := by
  exact Eventually.of_forall (fun j => by
    change finitePhase s (p j) = CandidateEventPhase.decode phi (CandidateEventPhase.observe phi s)
    rw [finitePhase_eq_decoded, CandidateEventPhase.phase_factorization phi])

-- All four marker identifications are calculated from literal observed
-- event pairs. The wrapper obtains its finite product from the actual same-U
-- return law, with no independent candidate product premise.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (phi : Vec ≃ₗ[ℝ] E) {compact : Bool} {Index : Type*}
    (U : ActualPhaseCharacter.TransportGroup) {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (pₐ : ℕ → GeneratedSectionPresentations.Presentation (enrich s))
    (pᵦ : ℕ → GeneratedSectionPresentations.Presentation (enrich t))
    (p𝒸 : ℕ → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U s)))
    (p𝒹 : ℕ → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U t))) :
    CandidateEventPhase.decode phi (CandidateEventPhase.observe phi (transportState compact Index U t)) *
        CandidateEventPhase.decode phi (CandidateEventPhase.observe phi s) =
      CandidateEventPhase.decode phi (CandidateEventPhase.observe phi (transportState compact Index U s)) *
        CandidateEventPhase.decode phi (CandidateEventPhase.observe phi t) := by
  exact ratio_of_actual_marker_comparisons (observationPresentations phi) atTop U hs ht
    (observation_stable phi s) (observation_stable phi t)
    (observation_stable phi (transportState compact Index U s))
    (observation_stable phi (transportState compact Index U t))
    (CandidateEventPhase.decode phi)
    (CandidateEventPhase.decode_continuous phi).continuousAt
    (CandidateEventPhase.decode_continuous phi).continuousAt
    (CandidateEventPhase.decode_continuous phi).continuousAt
    (CandidateEventPhase.decode_continuous phi).continuousAt
    pₐ pᵦ p𝒸 p𝒹 PUnit.unit PUnit.unit PUnit.unit PUnit.unit
    (observation_scalar_stage phi s pₐ) (observation_scalar_stage phi t pᵦ)
    (observation_scalar_stage phi _ p𝒸) (observation_scalar_stage phi _ p𝒹)

-- Four unique, continuous scalar limits alone do not supply the product.
-- This diagnostic isolates the missing stage identity rather than asserting
-- that these constants constitute an alternative reproductive model.
example :
    (constantInputs ℂ).StableAt atTop 1 1 ∧
    (constantInputs ℂ).StableAt atTop 2 2 ∧
    (constantInputs ℂ).StableAt atTop 3 3 ∧
    (constantInputs ℂ).StableAt atTop 4 4 ∧
    (4 : ℂ) * 1 ≠ 3 * 2 := by
  exact ⟨constant_stable 1, constant_stable 2, constant_stable 3,
    constant_stable 4, by norm_num⟩

#print axioms ratio_of_stable_readouts
#print axioms ratio_of_realized_readouts
#print axioms transported_scalar_limit
#print axioms ratio_of_transported_readouts
#print axioms ratio_of_actual_marker_comparisons
