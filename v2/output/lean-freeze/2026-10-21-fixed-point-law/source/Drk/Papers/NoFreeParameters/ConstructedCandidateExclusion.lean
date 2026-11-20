import Drk.Papers.NoFreeParameters.ConstructedSelection
import Drk.Papers.NoFreeParameters.ConstructedUniqueness
import Drk.Papers.NoFreeParameters.SelectedGeneratorIdentification
import Drk.Papers.NoFreeParameters.ActualStateTopology
import Drk.Papers.NoFreeParameters.QuaternionicCandidateRuleExclusion
import Drk.Papers.NoFreeParameters.OctonionicConvolutionReturn
import Drk.Papers.NoFreeParameters.QuaternionicFiniteProbeExclusion
import Drk.Papers.NoFreeParameters.OctonionicEvaluationPresentationExclusion
import Drk.Papers.NoFreeParameters.QuaternionicRelativeConstruction
import Drk.Papers.NoFreeParameters.OctonionicLeftReturnConstruction
import Drk.Papers.NoFreeParameters.RealScalarConvolutionObstruction
import Drk.Papers.NoFreeParameters.RealHomogeneousCubicObstruction
import Drk.Papers.NoFreeParameters.RealHomogeneousPowerReturn

/-!
Close the recursive-admission comparison for the implemented candidates.
The CH2/CP2 successor has its actual recursive branch and evaluated section
presentations, in the faithful topology on every carried field. The constructed
real, quaternionic and octonionic convolution actions have NO admitted states:
prior production, already required by AdmittedDomain, would supply the
transition their calculated reproducing integrals forbid.

The quaternionic compact obstruction covers every positive affine dimension
and every homogeneous carrier of dimension at least two. It therefore
rejects a joint compact/noncompact candidate that requires that compact face,
without needing a separate failure of the one-dimensional inverse face.
The inverse constructor is also excluded directly in dimension at least two.
The inverse octonionic endpoint uses only strictly interior source and sampling
labels. The compact endpoint permits arbitrary full octonionic samples; three
interior source probes already contradict the reproduction identity.

These conclusions concern the displayed candidate kernels and actual actions.
They neither classify arbitrary kernels nor identify the complex successor's
pullback action with the noncomplex convolution actions. No primitive-line,
phase-covariance or additional datum requirement is introduced.

The real cases use the SAME predecessor and constructed-evaluation argument
as H/O. No additional primitive response or separate kernel-identification
premise is imposed on R within this constructor comparison. General coverage
of every possible realization is a separate question for all the families.

The direct-return certificate also connects the existing quaternionic inverse
phase events to failure of compact return by their SAME generated operators,
and the octonionic left-return obstruction to empty admission. These paths
do not require the evaluation-family premises of the separate certificate.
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

/-- The same admission argument used below for H/O excludes both real
signed cubic point-evaluation constructors. Nontriviality supplies the
interior probe, so no nonzero primitive-response premise is required. -/
-- Review role: MAIN | ConstructedCandidateExclusion.real_signed_admitted_empty
theorem real_signed_admitted_empty
    {E Ω State : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [MeasurableSpace Ω]
    (compact : Bool) (μ : Measure Ω) (label : Ω → RealScalarConvolutionObstruction.Ball E)
    (kernelIn : State → RealScalarConvolutionObstruction.Ball E →
      RealScalarConvolutionObstruction.Ball E → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (RealScalarConvolutionObstruction.proposal compact
      μ label kernelIn extra next).AdmittedDomain) (s : State) : ¬ D.admitted s := by
  obtain ⟨z, hz⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hzb : ‖z‖ < 1 := by rw [hz]; norm_num
  have hzne : z ≠ 0 := by intro h; simp [h] at hz
  exact not_admitted_of_no_transition _ D
    (RealScalarConvolutionObstruction.no_transition compact μ label kernelIn extra next
      ⟨z, hzb⟩ hzne D) s

/-- The real homogeneous compact face uses the very same exact-predecessor
argument as the quaternionic homogeneous face. Samples may occupy the full
carrier; two distinct coordinates supply the finite obstruction. -/
-- Review role: MAIN | ConstructedCandidateExclusion.real_homogeneous_admitted_empty
theorem real_homogeneous_admitted_empty
    {ι Ω State : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (i j : ι) (hij : i ≠ j) (μ : Measure Ω) (label : Ω → ι → ℝ)
    (kernelIn : State → (ι → ℝ) → (ι → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (RealHomogeneousCubicObstruction.proposal i
      μ label kernelIn extra next).AdmittedDomain) (s : State) : ¬ D.admitted s :=
  not_admitted_of_no_transition _ D
    (RealHomogeneousCubicObstruction.no_transition i j hij μ label kernelIn extra next D) s

/-- Failure of the compact affine candidate excludes even prior admission.
The same positive measure and every ambient sample are retained. -/
-- Review role: MAIN | ConstructedCandidateExclusion.quaternionic_compact_admitted_empty
theorem quaternionic_compact_admitted_empty
    {ι Ω State : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → ι → Quaternion ℝ)
    (kernelIn : State → (ι → Quaternion ℝ) → (ι → Quaternion ℝ) → Quaternion ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (QuaternionicConvolutionReturn.proposal μ label kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s :=
  not_admitted_of_no_transition _ D
    (QuaternionicConvolutionReturn.no_transition μ label kernelIn extra next D) s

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

/-- The specified noncompact quaternionic constructor also fails directly
in dimension at least two. The closed-ball support is carried by its labels. -/
-- Review role: MAIN | ConstructedCandidateExclusion.quaternionic_inverse_admitted_empty
theorem quaternionic_inverse_admitted_empty
    {ι Ω State : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → QuaternionicInverseConvolutionReturn.ClosedBall ι)
    (kernelIn : State → (ι → Quaternion ℝ) → (ι → Quaternion ℝ) → Quaternion ℝ)
    (extra : State → Prop) (next : State → State) (hdim : 2 ≤ Fintype.card ι)
    (D : (QuaternionicInverseConvolutionReturn.proposal
      μ label kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s :=
  not_admitted_of_no_transition _ D
    (QuaternionicInverseConvolutionReturn.no_transition μ label kernelIn extra next hdim D) s

/-- The literal octonionic candidate cannot admit even one prior-produced
state. All kernel evaluations in this constructor are strictly interior. -/
-- Review role: MAIN | ConstructedCandidateExclusion.octonionic_admitted_empty
theorem octonionic_admitted_empty
    {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → OctonionicConvolutionReturn.Ball)
    (kernelIn : State → OctonionicConvolutionReturn.Ball →
      OctonionicConvolutionReturn.Ball → OctonionicBoundaryObstruction.Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (OctonionicConvolutionReturn.interiorProposal
      μ label kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s :=
  not_admitted_of_no_transition _ D
    (OctonionicConvolutionReturn.no_interior_transition μ label kernelIn extra next D) s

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

/-- Positive complex witnesses and negative noncomplex admission statements
under the common recursive rule. Constructor data remain visible; neither a
classification premise nor an independent return identity is requested. -/
-- Review role: MAIN | ConstructedCandidateExclusion.candidate_exclusion_certificate
theorem candidate_exclusion_certificate
    {ι ΩH ΩO StateH StateO : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ΩH] [MeasurableSpace ΩO]
    (μH : Measure ΩH) (labelH : ΩH → ι → Quaternion ℝ)
    (kernelH : StateH → (ι → Quaternion ℝ) → (ι → Quaternion ℝ) → Quaternion ℝ)
    (extraH : StateH → Prop) (nextH : StateH → StateH)
    (DH : (QuaternionicConvolutionReturn.proposal
      μH labelH kernelH extraH nextH).AdmittedDomain)
    (μO : Measure ΩO) (labelO : ΩO → OctonionicConvolutionReturn.Ball)
    (kernelO : StateO → OctonionicConvolutionReturn.Ball →
      OctonionicConvolutionReturn.Ball → OctonionicBoundaryObstruction.Horizontal)
    (extraO : StateO → Prop) (nextO : StateO → StateO)
    (DO : (OctonionicConvolutionReturn.interiorProposal
      μO labelO kernelO extraO nextO).AdmittedDomain) :
    (∀ compact : Bool,
      (IntrinsicPhaseSuccessor.gluedDomain compact Unit).ReproductiveBranch ∧
        Analytic.Realizes (GeneratedSectionPresentations.presentations compact Unit)
          Filter.atTop (IntrinsicPhaseSuccessor.gluedProposal compact Unit)) ∧
      (∀ s, ¬ DH.admitted s) ∧ (∀ s, ¬ DO.admitted s) :=
  ⟨fun compact => complex_certificate compact Unit,
    quaternionic_compact_admitted_empty μH labelH kernelH extraH nextH DH,
    octonionic_admitted_empty μO labelO kernelO extraO nextO DO⟩

/-- Connect the broadened evaluation exclusions to the existing positive
recursive construction. H value frames may be singular away from nine
probes; O may use any action realizing evaluation-generated stages, not just
convolution. The finite Gram and target-value formulas are calculated by
the imported suppliers. No primitive descent, C7, global frame inverse,
independent kernel formula, or finite Gram-stage identity is requested.
For every admitted O state, the same certificate also supplies nonnegative
packet energy for its maintained kernel, without identifying that kernel
with a formula. The excluded literal endpoint violates this requirement. -/
-- Review role: MAIN | ConstructedCandidateExclusion.evaluation_candidate_exclusion_certificate
theorem evaluation_candidate_exclusion_certificate
    {Ω StateH StateO I H V : Type*} [MeasurableSpace Ω] [TopologicalSpace StateO]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (B : Quaternion ℝ → Quaternion ℝ →L[ℝ] V)
    (hB : ∀ a, Function.Injective (B (QuaternionicFiniteProbeExclusion.probe a)))
    (μ : Measure Ω) (label : Ω → Quaternion ℝ)
    (kernelIn : StateH → Quaternion ℝ → Quaternion ℝ → (V →L[ℝ] V))
    (extra : StateH → Prop) (next : StateH → StateH)
    (DH : (CarriedKernelConvolution.proposal
      (EvaluationKernelReproduction.kernel (QuaternionicFiniteProbeExclusion.framedEvaluation B))
      (QuaternionicFiniteProbeExclusion.framed_kernel_nonzero B hB)
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain)
    (PO : ClosureProposal OctonionicEvaluationPresentationExclusion.Kernel StateO)
    (A : Analytic.Presentations StateO
      ((OctonionicEvaluationReproduction.Ball →
        H →L[ℝ] OctonionicEvaluationReproduction.Value) × StateO) I)
    (l : Filter I) [Filter.NeBot l]
    (hreal : Analytic.Realizes
      (OctonionicEvaluationPresentationExclusion.evaluationPresentations A) l PO) :
    (∀ compact : Bool,
      (IntrinsicPhaseSuccessor.gluedDomain compact Unit).ReproductiveBranch ∧
        Analytic.Realizes (GeneratedSectionPresentations.presentations compact Unit)
          Filter.atTop (IntrinsicPhaseSuccessor.gluedProposal compact Unit)) ∧
      (∀ s, ¬ DH.admitted s) ∧
      (∀ s t, PO.action s ≠ some (OctonionicOperatorKernelObstruction.operatorKernel, t)) ∧
      (∀ DO : PO.AdmittedDomain, ∀ s, DO.admitted s →
        0 ≤ OctonionicEvaluationPresentationExclusion.packetEnergy PO.kernel) :=
  ⟨fun compact => complex_certificate compact Unit,
    QuaternionicFiniteProbeExclusion.framed_admitted_empty B hB μ label kernelIn extra next DH,
    OctonionicEvaluationPresentationExclusion.no_literal_output PO A l hreal,
    fun DO _ hs => OctonionicEvaluationPresentationExclusion.admitted_packetEnergy_nonneg
      PO DO A l hreal hs⟩

/-- Simpler direct-return paths. Quaternionic phase admission and the common
generator are supplied by the actual inverse construction; the SAME phase
event fails compact return. The octonionic actual left return has no admitted
states. No evaluator identification, Gram packet, measure, C7, primitive line,
or independently supplied phase-admission premise is used in this certificate.
The displayed pair/left constructions and their kernel representatives remain
the scope of the statement. -/
-- Review role: MAIN | ConstructedCandidateExclusion.direct_return_candidate_exclusion_certificate
theorem direct_return_candidate_exclusion_certificate
    {Index StateO : Type*}
    (kernelIn : StateO → OctonionicBoundaryObstruction.Horizontal →
      OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal)
    (extra : StateO → Prop) (z : StateO → OctonionicBoundaryObstruction.Vertical)
    (next : StateO → StateO)
    (DO : (OctonionicLeftReturnConstruction.proposal kernelIn extra z next).AdmittedDomain) :
    (∀ compact : Bool,
      (IntrinsicPhaseSuccessor.gluedDomain compact Unit).ReproductiveBranch ∧
        Analytic.Realizes (GeneratedSectionPresentations.presentations compact Unit)
          Filter.atTop (IntrinsicPhaseSuccessor.gluedProposal compact Unit)) ∧
      (∀ s : QuaternionicRelativeConstruction.State Index,
        QuaternionicRelativeConstruction.Admitted false s →
          ∃ r x y,
            let t := QuaternionicRelativeConstruction.phaseState s
              QuaternionicGeneratorContraction.iUnit r
            (QuaternionicRelativeConstruction.domain false Index).Transition t
                (QuaternionicRelativeConstruction.step t) ∧
              ConstructedKernelReturnConnections.quaternionicKernel true
                (QuaternionicRelativeConstruction.stateGenerator t x)
                (QuaternionicRelativeConstruction.stateGenerator t y) ≠
                  ConstructedKernelReturnConnections.quaternionicKernel true x y) ∧
      (∀ s, ¬ DO.admitted s) :=
  ⟨fun compact => complex_certificate compact Unit,
    fun _ hs => QuaternionicRelativeConstruction.inverse_event_compact_failure hs,
    OctonionicLeftReturnConstruction.admitted_empty kernelIn extra z next DO⟩

end Drk.FPL.ConstructedCandidateExclusion
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
