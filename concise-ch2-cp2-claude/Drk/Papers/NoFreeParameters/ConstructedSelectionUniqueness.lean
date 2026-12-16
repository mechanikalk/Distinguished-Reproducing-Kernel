import Drk.Papers.NoFreeParameters.ConstructedCandidateExclusion
import Drk.Papers.NoFreeParameters.SelectedKernelEquivalence
import Drk.Papers.NoFreeParameters.ConstructedDualUniqueness

/-!
Selection and uniqueness for the existing four-family constructed search.

The unchanged candidate certificate supplies the real, quaternionic and
octonionic exclusions, both implemented complex witnesses, and selection of
complex dimension two. The selected carrier return then has the canonical
unitary representative, with the same nonzero kernel at every admitted state.
The complete existing reproductive specification determines one signed kernel
family together with its whole-state output rule.

The signs remain distinct components of that family. These results concern the
displayed constructors and the implemented specification; they do not classify
arbitrary evaluators or identify an arbitrary whole-state `next` with the
implemented successor. No new proof hypothesis is added to the search.
-/

noncomputable section
namespace Drk.FPL.ConstructedSelectionUniqueness

open MeasureTheory Drk.DRK
open scoped ActualStateTopology

/-- The existing exclusions and dimension selection compose with canonical
kernel-return equivalence and uniqueness of the full signed implemented rule.
All model parameters and proof hypotheses are those of the original four-family
certificate; the normal-form and uniqueness clauses are conclusions. -/
-- Review role: MAIN | ConstructedSelectionUniqueness.four_family_uniqueness_certificate
theorem four_family_uniqueness_certificate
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
      (∀ (compact : Bool) (m : ℕ) (State : Type)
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
          (KernelJetCarrier.kernel compact 3 : GlobalReturnSuccessor.Kernel) ≠ 0 ∧
          (∀ t, D.admitted t →
            K₂ t = KernelJetCarrier.kernel compact 3 ∧
            GlobalReturnSelection.returnedKernel 2 u₂ v₂ K₂ t =
              KernelJetCarrier.kernel compact 3) ∧
          SelectedKernelEquivalence.KernelReturnEquivalent compact
            (CommutatorSelection.tangentGenerator u₂ v₂)
            SelectedKernelEquivalence.canonicalReturn) ∧
      (∃! solution : ConstructedDualUniqueness.KernelFamily ×
          ConstructedDualUniqueness.StateRule Unit,
        ConstructedDualUniqueness.SpecifiedFamily Unit solution) := by
  obtain ⟨hcomplex, hR, hH, hO, hdimension, _⟩ :=
    ConstructedCandidateExclusion.compact_four_family_certificate
      i j hij p hp μR labelR kernelR extraR nextR DR
      μH labelH kernelH extraH nextH hdim DH μO labelO kernelO extraO nextO DO
  exact ⟨hcomplex, hR, hH, hO, hdimension,
    fun compact m _ u v kernelIn extra next D _ hs hu htrace =>
      SelectedKernelEquivalence.selected_admitted_normal_form
        compact m u v kernelIn extra next D hs hu htrace,
    ConstructedDualUniqueness.exists_unique_specified_family Unit⟩

end Drk.FPL.ConstructedSelectionUniqueness
