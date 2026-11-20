import Drk.Papers.NoFreeParameters.ConstructedCandidateExclusion

#print axioms Drk.FPL.ConstructedCandidateExclusion.evaluation_candidate_exclusion_certificate

noncomputable section
open MeasureTheory Drk.DRK Drk.FPL
open ConstructedCandidateExclusion
open scoped ActualStateTopology

#print axioms complex_certificate
#print axioms complex_identification_certificate
#print axioms real_signed_admitted_empty
#print axioms real_homogeneous_admitted_empty
#print axioms quaternionic_compact_admitted_empty
#print axioms quaternionic_homogeneous_admitted_empty
#print axioms quaternionic_inverse_admitted_empty
#print axioms octonionic_admitted_empty
#print axioms octonionic_compact_admitted_empty
#print axioms compact_candidate_exclusion_certificate
#print axioms compact_four_family_certificate
#print axioms candidate_exclusion_certificate
#print axioms direct_return_candidate_exclusion_certificate

-- The evaluation certificate derives a necessary finite inequality on an
-- arbitrary maintained O kernel, not just rejection of a named formula.
-- No additional input is needed beyond its existing realization/admission.
example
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
      (OctonionicEvaluationPresentationExclusion.evaluationPresentations A) l PO)
    (DO : PO.AdmittedDomain) (s : StateO) (hs : DO.admitted s) :
    0 ≤ OctonionicEvaluationPresentationExclusion.packetEnergy PO.kernel :=
  (evaluation_candidate_exclusion_certificate
    B hB μ label kernelIn extra next DH PO A l hreal).2.2.2 DO s hs

-- Both surviving signs have genuine admitted states and evaluated limits.
-- The faithful ordinary topology is inferred; it is not a hypothesis.
example (compact : Bool) :
    (∃ s, (IntrinsicPhaseSuccessor.gluedDomain compact Unit).admitted s) ∧
      Analytic.Realizes (GeneratedSectionPresentations.presentations compact Unit)
        Filter.atTop (IntrinsicPhaseSuccessor.gluedProposal compact Unit) :=
  ⟨(complex_certificate compact Unit).1.nonempty,
    (complex_certificate compact Unit).2⟩

-- The selected witness already supplies its whole-output specification and
-- unique history; neither is an additional assumption on an admitted input.
example (compact : Bool) (Index : Type*)
    (s : GlobalReturnSuccessor.State compact Index)
    (hs : IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) :
    ∃! h : (ℕ → GlobalReturnSuccessor.State compact Index) ×
        (ℕ → GlobalReturnSuccessor.Kernel),
      h.1 0 = s ∧ ∀ n, ReproductiveSpecificationSymmetry.Specification
        (h.1 n) (h.2 n, h.1 (n + 1)) :=
  ((complex_identification_certificate compact Index).2.2 s hs).2.2

-- Extract uniqueness directly from the four-family certificate's selected
-- branch, retaining the very same excluded constructors and no Spec premise.
example
    {ιR ιH ΩR ΩH ΩO StateR StateH StateO : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιH] [Nonempty ιH]
    [MeasurableSpace ΩR] [MeasurableSpace ΩH] [MeasurableSpace ΩO]
    (i j : ιR) (hij : i ≠ j)
    (μR : Measure ΩR) (labelR : ΩR → ιR → ℝ)
    (kernelR : StateR → (ιR → ℝ) → (ιR → ℝ) → ℝ)
    (extraR : StateR → Prop) (nextR : StateR → StateR)
    (DR : (RealHomogeneousCubicObstruction.proposal i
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
      μO labelO kernelO extraO nextO).AdmittedDomain)
    (compact : Bool) (s : GlobalReturnSuccessor.State compact Unit)
    (hs : IntrinsicPhaseSuccessor.GluedAdmitted compact Unit s) :
    ∃! y, ReproductiveSpecificationSymmetry.Specification s y := by
  have hselected := (compact_four_family_certificate i j hij 3 (by decide)
    μR labelR kernelR extraR nextR DR μH labelH kernelH extraH nextH hdim DH
    μO labelO kernelO extraO nextO DO).1 compact
  have hgraph := (hselected.2.2 s hs).1
  refine ⟨_, (hgraph _).mpr rfl, ?_⟩
  intro y hy
  exact (hgraph y).mp hy

-- R uses the identical predecessor/actual-convolution admission test as H/O.
-- Neither a forward branch nor an independently nonzero primitive is needed.
example {E Ω State : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [MeasurableSpace Ω]
    (compact : Bool) (μ : Measure Ω) (label : Ω → RealScalarConvolutionObstruction.Ball E)
    (kernelIn : State → RealScalarConvolutionObstruction.Ball E →
      RealScalarConvolutionObstruction.Ball E → ℝ)
    (extra : State → Prop) (next : State → State) :
    ¬ ∃ D : (RealScalarConvolutionObstruction.proposal compact
      μ label kernelIn extra next).AdmittedDomain, ∃ s, D.admitted s := by
  rintro ⟨D, s, hs⟩
  exact real_signed_admitted_empty compact μ label kernelIn extra next D s hs

-- The real homogeneous compact face also rejects a history of any length,
-- with arbitrary sample labels including those outside the selected plane.
example {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → Fin 3 → ℝ)
    (kernelIn : State → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (RealHomogeneousCubicObstruction.proposal (0 : Fin 3)
      μ label kernelIn extra next).AdmittedDomain) (n : ℕ) (s t : State) :
    ¬ D.Chain n s t := by
  intro h
  exact real_homogeneous_admitted_empty (0 : Fin 3) 1 (by decide)
    μ label kernelIn extra next D s h.start_admitted

-- Affine H1 is already excluded through the required compact face;
-- no inverse-H1 claim or dimension-at-least-two premise is inserted.
example {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → Fin 1 → Quaternion ℝ)
    (kernelIn : State → (Fin 1 → Quaternion ℝ) → (Fin 1 → Quaternion ℝ) → Quaternion ℝ)
    (extra : State → Prop) (next : State → State) :
    ¬ ∃ D : (QuaternionicConvolutionReturn.proposal
      μ label kernelIn extra next).AdmittedDomain, ∃ s, D.admitted s := by
  rintro ⟨D, s, hs⟩
  exact quaternionic_compact_admitted_empty μ label kernelIn extra next D s hs

-- Empty admission rules out histories of EVERY length, even a zero-edge
-- history. No forward-branch assumption is needed.
example {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → Fin 2 → Quaternion ℝ)
    (kernelIn : State → (Fin 2 → Quaternion ℝ) → (Fin 2 → Quaternion ℝ) → Quaternion ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (QuaternionicCandidateRuleExclusion.homogeneousProposal
      μ label kernelIn extra next).AdmittedDomain) (n : ℕ) (s t : State) :
    ¬ D.Chain n s t := by
  intro h
  exact quaternionic_homogeneous_admitted_empty μ label kernelIn extra next
    (by decide) D s h.start_admitted

-- The noncompact H2 exclusion is independently available, without using
-- a compact face. Its closed-ball support belongs to the label type.
example {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → QuaternionicInverseConvolutionReturn.ClosedBall (Fin 2))
    (kernelIn : State → (Fin 2 → Quaternion ℝ) → (Fin 2 → Quaternion ℝ) → Quaternion ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (QuaternionicInverseConvolutionReturn.proposal
      μ label kernelIn extra next).AdmittedDomain) (s : State) :
    ¬ D.admitted s :=
  quaternionic_inverse_admitted_empty μ label kernelIn extra next (by decide) D s

-- All O sources/samples are interior and values stay full eight-dimensional.
-- Prior production, rather than an independently supplied forward branch,
-- suffices for the contradiction.
example {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → OctonionicConvolutionReturn.Ball)
    (kernelIn : State → OctonionicConvolutionReturn.Ball →
      OctonionicConvolutionReturn.Ball → OctonionicBoundaryObstruction.Horizontal)
    (extra : State → Prop) (next : State → State) :
    ¬ ∃ D : (OctonionicConvolutionReturn.interiorProposal
      μ label kernelIn extra next).AdmittedDomain, ∃ s, D.admitted s := by
  rintro ⟨D, s, hs⟩
  exact octonionic_admitted_empty μ label kernelIn extra next D s hs

-- The compact O face alone also excludes any admitted state, for arbitrary
-- positive measure, full-carrier samples, content and successor. No analytic
-- premise or nonzero phase-response hypothesis is added to admission.
example {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → OctonionicBoundaryObstruction.Horizontal)
    (kernelIn : State → OctonionicBoundaryObstruction.Horizontal →
      OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal)
    (extra : State → Prop) (next : State → State) :
    ¬ ∃ D : (OctonionicConvolutionReturn.compactProposal
      μ label kernelIn extra next).AdmittedDomain, ∃ s, D.admitted s := by
  rintro ⟨D, s, hs⟩
  exact octonionic_compact_admitted_empty μ label kernelIn extra next D s hs

-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
