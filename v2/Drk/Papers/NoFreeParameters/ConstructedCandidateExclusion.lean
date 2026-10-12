import Drk.Papers.NoFreeParameters.ConstructedSelection
import Drk.Papers.NoFreeParameters.ActualStateTopology
import Drk.Papers.NoFreeParameters.QuaternionicCandidateRuleExclusion
import Drk.Papers.NoFreeParameters.OctonionicConvolutionReturn

/-!
Close the recursive-admission comparison for the implemented candidates.
The CH2/CP2 successor has its actual recursive branch and evaluated section
presentations, in the faithful topology on every carried field. The tested
quaternionic and octonionic convolution actions have NO admitted states:
prior production, already required by AdmittedDomain, would supply the
transition their calculated reproducing integrals forbid.

The quaternionic compact obstruction covers every positive affine dimension
and every homogeneous carrier of dimension at least two. It therefore
rejects a joint compact/noncompact candidate that requires that compact face,
without needing a separate failure of the one-dimensional inverse face.
The inverse constructor is also excluded directly in dimension at least two.
The octonionic endpoint uses only strictly interior source and sampling labels.

These conclusions concern the displayed candidate kernels and actual actions.
They neither classify arbitrary kernels nor identify the complex successor's
pullback action with the noncomplex convolution actions. No primitive-line,
phase-covariance or additional datum requirement is introduced.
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

end Drk.FPL.ConstructedCandidateExclusion
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
