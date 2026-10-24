import Drk.Papers.NoFreeParameters.ConstructedSelection
import Drk.Papers.NoFreeParameters.ConstructedUniqueness
import Drk.Papers.NoFreeParameters.SelectedGeneratorIdentification
import Drk.Papers.NoFreeParameters.ActualStateTopology
import Drk.Papers.NoFreeParameters.QuaternionicCandidateRuleExclusion
import Drk.Papers.NoFreeParameters.OctonionicConvolutionReturn
import Drk.Papers.NoFreeParameters.RealHomogeneousPowerReturn

/-!
Paper extraction of the compact four-family admission certificate.
The retained declarations combine the real homogeneous-power, quaternionic
homogeneous norm-cubic, and octonionic compact norm-cubic exclusions with the
complex dimension selection, identified return, and unique specified history.

This is a copy-only reduction: the retained theorem statements and proof
bodies are unchanged. Alternative inverse, evaluation, and direct-return
certificates remain in the original source archive.
-/

noncomputable section
namespace Drk.FPL.ConstructedCandidateExclusion

open MeasureTheory Drk.DRK
open scoped ActualStateTopology

private theorem not_admitted_of_no_transition
    {Kernel State : Type*} [Zero Kernel] (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain) (h : ∀ s t, ¬ D.Transition s t) (s : State) :
    ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact h p s ⟨hp, hout, hs⟩

/-- Both complex signs have an actual recursive evaluation realization in
the ordinary faithful topology; no topology hypothesis is supplied here. -/
-- Review role: MAIN | ConstructedCandidateExclusion.complex_certificate
theorem complex_certificate (compact : Bool) (Index : Type*) :
    (IntrinsicPhaseSuccessor.gluedDomain compact Index).ReproductiveBranch ∧
      Analytic.Realizes (GeneratedSectionPresentations.presentations compact Index)
        Filter.atTop (IntrinsicPhaseSuccessor.gluedProposal compact Index) :=
  ⟨IntrinsicPhaseSuccessor.glued_branch compact Index,
    GeneratedSectionPresentations.presentations_realize compact Index⟩

/-- The selected complex witness includes its full defining specification,
not just its dimension. Every admitted input has the canonical returned
kernel, the specified whole successor, and a unique specified history. -/
-- Review role: MAIN | ConstructedCandidateExclusion.complex_identification_certificate
theorem complex_identification_certificate (compact : Bool) (Index : Type*) :
    (IntrinsicPhaseSuccessor.gluedDomain compact Index).ReproductiveBranch ∧
      Analytic.Realizes (GeneratedSectionPresentations.presentations compact Index)
        Filter.atTop (IntrinsicPhaseSuccessor.gluedProposal compact Index) ∧
      ∀ s : GlobalReturnSuccessor.State compact Index,
        IntrinsicPhaseSuccessor.GluedAdmitted compact Index s →
        (∀ y, ReproductiveSpecificationSymmetry.Specification s y ↔
          y = (KernelJetCarrier.kernel compact 3,
            (IntrinsicPhaseSuccessor.gluedProposal compact Index).successor s)) ∧
        (IntrinsicPhaseSuccessor.gluedProposal compact Index).action s =
          some (KernelJetCarrier.kernel compact 3,
            (IntrinsicPhaseSuccessor.gluedProposal compact Index).successor s) ∧
        ∃! h : (ℕ → GlobalReturnSuccessor.State compact Index) ×
            (ℕ → GlobalReturnSuccessor.Kernel),
          h.1 0 = s ∧ ∀ n,
            ReproductiveSpecificationSymmetry.Specification
              (h.1 n) (h.2 n, h.1 (n + 1)) := by
  obtain ⟨hbranch, hreal⟩ := complex_certificate compact Index
  refine ⟨hbranch, hreal, ?_⟩
  intro s hs
  have hactual := ReproductiveSpecificationSymmetry.actual_output_satisfies hs
  have hk : IntrinsicPhaseSuccessor.gluedKernel compact Index s =
      KernelJetCarrier.kernel compact 3 :=
    (ReproductiveSpecificationSymmetry.exact_return_and_admission hactual).1
  have hspecified : ReproductiveSpecificationSymmetry.Specification s
      (KernelJetCarrier.kernel compact 3,
        (IntrinsicPhaseSuccessor.gluedProposal compact Index).successor s) := by
    simpa only [hk] using hactual
  refine ⟨?_, (ReproductiveSpecificationSymmetry.specification_iff_actual_output s _).mp
    hspecified |>.2, ConstructedUniqueness.exists_unique_history s hs⟩
  intro y
  constructor
  · intro hy
    exact ReproductiveSpecificationSymmetry.output_unique hy hspecified
  · intro hy
    rw [hy]
    exact hspecified

/-- Homogeneous compact labels, including samples off the tested plane and
at infinity, obey the same empty-admission conclusion. -/
-- Review role: MAIN | ConstructedCandidateExclusion.quaternionic_homogeneous_admitted_empty
theorem quaternionic_homogeneous_admitted_empty
    {ι Ω State : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → ι → Quaternion ℝ)
    (kernelIn : State → (ι → Quaternion ℝ) → (ι → Quaternion ℝ) → Quaternion ℝ)
    (extra : State → Prop) (next : State → State) (hdim : 2 ≤ Fintype.card ι)
    (D : (QuaternionicCandidateRuleExclusion.homogeneousProposal
      μ label kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s :=
  not_admitted_of_no_transition _ D
    (QuaternionicCandidateRuleExclusion.no_transition μ label kernelIn extra next hdim D) s

/-- The compact octonionic face independently has empty admission. Its
three-probe contradiction receives integrability and exact reproduction from
the actual transition, with no restriction on the full-carrier samples. -/
-- Review role: MAIN | ConstructedCandidateExclusion.octonionic_compact_admitted_empty
theorem octonionic_compact_admitted_empty
    {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → OctonionicBoundaryObstruction.Horizontal)
    (kernelIn : State → OctonionicBoundaryObstruction.Horizontal →
      OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (OctonionicConvolutionReturn.compactProposal
      μ label kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s :=
  OctonionicConvolutionReturn.compact_admitted_empty μ label kernelIn extra next D s

/-- The required compact faces suffice for this comparison: no noncompact
flow, boundary readout, or additional analytic premise is needed. Measures,
sampling labels, carried content and successors remain arbitrary within the
displayed homogeneous H and affine O kernel/action families. -/
-- Review role: MAIN | ConstructedCandidateExclusion.compact_candidate_exclusion_certificate
theorem compact_candidate_exclusion_certificate
    {ι ΩH ΩO StateH StateO : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ΩH] [MeasurableSpace ΩO]
    (μH : Measure ΩH) (labelH : ΩH → ι → Quaternion ℝ)
    (kernelH : StateH → (ι → Quaternion ℝ) → (ι → Quaternion ℝ) → Quaternion ℝ)
    (extraH : StateH → Prop) (nextH : StateH → StateH) (hdim : 2 ≤ Fintype.card ι)
    (DH : (QuaternionicCandidateRuleExclusion.homogeneousProposal
      μH labelH kernelH extraH nextH).AdmittedDomain)
    (μO : Measure ΩO) (labelO : ΩO → OctonionicBoundaryObstruction.Horizontal)
    (kernelO : StateO → OctonionicBoundaryObstruction.Horizontal →
      OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal)
    (extraO : StateO → Prop) (nextO : StateO → StateO)
    (DO : (OctonionicConvolutionReturn.compactProposal
      μO labelO kernelO extraO nextO).AdmittedDomain) :
    (∀ compact : Bool,
      (IntrinsicPhaseSuccessor.gluedDomain compact Unit).ReproductiveBranch ∧
        Analytic.Realizes (GeneratedSectionPresentations.presentations compact Unit)
          Filter.atTop (IntrinsicPhaseSuccessor.gluedProposal compact Unit)) ∧
      (∀ s, ¬ DH.admitted s) ∧ (∀ s, ¬ DO.admitted s) :=
  ⟨fun compact => complex_certificate compact Unit,
    quaternionic_homogeneous_admitted_empty μH labelH kernelH extraH nextH hdim DH,
    octonionic_compact_admitted_empty μO labelO kernelO extraO nextO DO⟩

/-- Put every real homogeneous degree p ≥ 2 into the existing H/O compact
comparison without changing its logical standard. The degree is independent
of the coordinate count; p = n + 1 covers every positive projective dimension. Each excluded constructor has empty admission; both
implemented complex signs retain their actual recursive evaluation witness,
its full specified output and its unique history at each admitted input.
The same certificate includes dimension-variable selection from prior
production: the unit-anchor, trace-balanced complex return has an admitted
state exactly at m=2. Forward branch existence is not a premise of that
necessity implication. From each such admitted state it recovers the phase and identifies
the same generator, maintained kernel, and finite section evaluations with
the implemented shared return. Dimension and phase are conclusions.
Every exclusion below consumes its own internally derived return identities;
none depends on the alternative cubic-evaluator supplier hypotheses.
This certificate does not add an exhaustiveness claim about arbitrary
kernel/action laws. -/
-- Review role: MAIN | ConstructedCandidateExclusion.compact_four_family_certificate
theorem compact_four_family_certificate
    {ιR ιH ΩR ΩH ΩO StateR StateH StateO : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιH] [Nonempty ιH]
    [MeasurableSpace ΩR] [MeasurableSpace ΩH] [MeasurableSpace ΩO]
    (i j : ιR) (hij : i ≠ j) (p : ℕ) (hp : 2 ≤ p)
    (μR : Measure ΩR) (labelR : ΩR → ιR → ℝ)
    (kernelR : StateR → (ιR → ℝ) → (ιR → ℝ) → ℝ)
    (extraR : StateR → Prop) (nextR : StateR → StateR)
    (DR : (RealHomogeneousPowerReturn.proposal p i
      μR labelR kernelR extraR nextR).AdmittedDomain)
    (μH : Measure ΩH) (labelH : ΩH → ιH → Quaternion ℝ)
    (kernelH : StateH → (ιH → Quaternion ℝ) → (ιH → Quaternion ℝ) → Quaternion ℝ)
    (extraH : StateH → Prop) (nextH : StateH → StateH) (hdim : 2 ≤ Fintype.card ιH)
    (DH : (QuaternionicCandidateRuleExclusion.homogeneousProposal
      μH labelH kernelH extraH nextH).AdmittedDomain)
    (μO : Measure ΩO) (labelO : ΩO → OctonionicBoundaryObstruction.Horizontal)
    (kernelO : StateO → OctonionicBoundaryObstruction.Horizontal →
      OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal)
    (extraO : StateO → Prop) (nextO : StateO → StateO)
    (DO : (OctonionicConvolutionReturn.compactProposal
      μO labelO kernelO extraO nextO).AdmittedDomain) :
    (∀ compact : Bool,
      (IntrinsicPhaseSuccessor.gluedDomain compact Unit).ReproductiveBranch ∧
        Analytic.Realizes (GeneratedSectionPresentations.presentations compact Unit)
          Filter.atTop (IntrinsicPhaseSuccessor.gluedProposal compact Unit) ∧
        ∀ s : GlobalReturnSuccessor.State compact Unit,
          IntrinsicPhaseSuccessor.GluedAdmitted compact Unit s →
          (∀ y, ReproductiveSpecificationSymmetry.Specification s y ↔
            y = (KernelJetCarrier.kernel compact 3,
              (IntrinsicPhaseSuccessor.gluedProposal compact Unit).successor s)) ∧
          (IntrinsicPhaseSuccessor.gluedProposal compact Unit).action s =
            some (KernelJetCarrier.kernel compact 3,
              (IntrinsicPhaseSuccessor.gluedProposal compact Unit).successor s) ∧
          ∃! h : (ℕ → GlobalReturnSuccessor.State compact Unit) ×
              (ℕ → GlobalReturnSuccessor.Kernel),
            h.1 0 = s ∧ ∀ n,
              ReproductiveSpecificationSymmetry.Specification
                (h.1 n) (h.2 n, h.1 (n + 1))) ∧
      (∀ s, ¬ DR.admitted s) ∧ (∀ s, ¬ DH.admitted s) ∧ (∀ s, ¬ DO.admitted s) ∧
      (∀ (compact : Bool) (m : ℕ),
        (∃ (State : Type) (u v : GlobalReturnSelection.Coordinate m)
          (kernelIn : State → GlobalReturnSelection.Kernel m)
          (extra : State → Prop) (next : State → State)
          (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain),
            (∑ i, Complex.normSq (u i) = 1) ∧
            (CommutatorSelection.tangentGenerator u v).trace = 0 ∧
            (∃ s, D.admitted s)) ↔ m = 2) ∧
      ∀ (compact : Bool) (m : ℕ) (State : Type)
        (u v : GlobalReturnSelection.Coordinate m)
        (kernelIn : State → GlobalReturnSelection.Kernel m)
        (extra : State → Prop) (next : State → State)
        (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
        (s : State) (_hs : D.admitted s)
        (_hu : ∑ i, Complex.normSq (u i) = 1)
        (_htrace : (CommutatorSelection.tangentGenerator u v).trace = 0),
        ∃ h : m = 2,
          let u₂ : Fin 2 → ℂ := h ▸ u
          let v₂ : Fin 2 → ℂ := h ▸ v
          let K₂ : State → GlobalReturnSelection.Kernel 2 := h ▸ kernelIn
          ∃! δ : ℂ,
            ‖δ‖ = 1 ∧ CommutatorSelection.tangentGenerator u₂ v₂ =
              GlobalReturnSuccessor.sharedReturn δ u₂ ∧
            (∀ s, D.admitted s →
              K₂ s = KernelJetCarrier.kernel compact 3 ∧
              GlobalReturnSelection.returnedKernel 2 u₂ v₂ K₂ s =
                KernelJetCarrier.kernel compact 3) ∧
            (∀ (f : (Fin 2 → ℂ) → ℂ)
              (e : SectionPresentationTransport.Expansion compact 3 f),
              SectionPresentationTransport.evaluate compact 3
                (CommutatorSelection.tangentGenerator u₂ v₂) f e =
                KernelSectionTransport.pullback (GlobalReturnSuccessor.sharedReturn δ u₂) f) := by
  obtain ⟨_, hH, hO⟩ := compact_candidate_exclusion_certificate
    μH labelH kernelH extraH nextH hdim DH μO labelO kernelO extraO nextO DO
  exact ⟨fun compact => complex_identification_certificate compact Unit,
    RealHomogeneousPowerReturn.admitted_empty p hp i j hij
      μR labelR kernelR extraR nextR DR,
    hH, hO, ConstructedSelection.unit_trace_admission_iff_dimension_two,
    fun compact m _ u v kernelIn extra next D _ hs hu htrace =>
      SelectedGeneratorIdentification.selected_admitted_identification
        compact m u v kernelIn extra next D hs hu htrace⟩

end Drk.FPL.ConstructedCandidateExclusion
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
