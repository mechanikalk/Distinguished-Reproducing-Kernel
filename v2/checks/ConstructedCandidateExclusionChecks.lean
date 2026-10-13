import Drk.Papers.NoFreeParameters.ConstructedCandidateExclusion

#print axioms Drk.FPL.ConstructedCandidateExclusion.evaluation_candidate_exclusion_certificate

noncomputable section
open MeasureTheory Drk.DRK Drk.FPL
open ConstructedCandidateExclusion
open scoped ActualStateTopology

#print axioms complex_certificate
#print axioms quaternionic_compact_admitted_empty
#print axioms quaternionic_homogeneous_admitted_empty
#print axioms quaternionic_inverse_admitted_empty
#print axioms octonionic_admitted_empty
#print axioms octonionic_compact_admitted_empty
#print axioms compact_candidate_exclusion_certificate
#print axioms candidate_exclusion_certificate
#print axioms direct_return_candidate_exclusion_certificate

-- Both surviving signs have genuine admitted states and evaluated limits.
-- The faithful ordinary topology is inferred; it is not a hypothesis.
example (compact : Bool) :
    (∃ s, (IntrinsicPhaseSuccessor.gluedDomain compact Unit).admitted s) ∧
      Analytic.Realizes (GeneratedSectionPresentations.presentations compact Unit)
        Filter.atTop (IntrinsicPhaseSuccessor.gluedProposal compact Unit) :=
  ⟨(complex_certificate compact Unit).1.nonempty,
    (complex_certificate compact Unit).2⟩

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
