import Drk.Papers.NoFreeParameters.RecursiveDefectSelection

/-!
Structural interface diagnostics only, not analytic DRK realizations.
An admitted branch can have changing whole states while an unadmitted input
has a kernel defect. The defective input alone cannot reject that branch.
-/

noncomputable section
namespace Drk.Audit.RecursiveDefectSelection
open Drk.DRK
open Drk.FPL

private def proposal : ClosureProposal ℕ (Fin 3) where
  kernel := 1
  kernel_ne_zero := by decide
  properlyCarries := fun _ _ => True
  action := fun s => if s = 0 then some (1, 1)
    else if s = 1 then some (1, 0) else some (2, 2)

private def domain : proposal.AdmittedDomain where
  admitted := fun s => s = 0 ∨ s = 1
  wellDefined := by
    rintro s (rfl | rfl) <;> exact ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := by
    rintro s (rfl | rfl)
    · exact ⟨1, Or.inr rfl, rfl⟩
    · exact ⟨0, Or.inl rfl, rfl⟩

private theorem changing_branch_with_unadmitted_defect :
    domain.ReproductiveBranch ∧ domain.Transition 0 1 ∧
      (0 : Fin 3) ≠ 1 ∧ ¬ domain.admitted 2 ∧ proposal.action 2 = some (2, 2) := by
  refine ⟨?_, ⟨Or.inl rfl, rfl, Or.inr rfl⟩, by decide,
    by change ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1); decide, rfl⟩
  refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
  rintro s (rfl | rfl)
  · exact ⟨1, Or.inl rfl, rfl, Or.inr rfl⟩
  · exact ⟨0, Or.inr rfl, rfl, Or.inl rfl⟩

private def emptyDomain : proposal.AdmittedDomain where
  admitted := fun _ => False
  wellDefined := False.elim
  carries := False.elim
  prior := False.elim

private theorem empty_domain_has_no_branch : ¬ emptyDomain.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  exact hs

-- Positive survivor consistency test. The chosen structural branch below is
-- not claimed to be an intrinsically generated analytic DRK realization.
private abbrev Point := Fin 2 → ℂ

private def ch2Kernel : Point → Point → ℂ := KernelJetCarrier.kernel false 3

private def changingCH2Proposal : ClosureProposal (Point → Point → ℂ) ℤ where
  kernel := ch2Kernel
  kernel_ne_zero := by
    intro h
    have hzero := congrFun (congrFun h 0) 0
    norm_num [ch2Kernel, KernelJetCarrier.kernel, KernelJetCarrier.overlap] at hzero
  properlyCarries := fun _ _ => True
  action := fun s => some (ch2Kernel, s + 1)

private def changingCH2Domain : changingCH2Proposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := by
    intro s _
    refine ⟨s - 1, trivial, ?_⟩
    change some (ch2Kernel, s - 1 + 1) = some (ch2Kernel, s)
    rw [sub_add_cancel]

private def changingCH2Branch : changingCH2Domain.ReproductiveBranch where
  nonempty := ⟨0, trivial⟩
  continues := fun {s} hs => ⟨s + 1, hs, rfl, trivial⟩

private def first : Point := ![1, 0]
private def second : Point := ![0, 1]

private theorem quarter_unitary :
    (CommutatorSelection.tangentGenerator first second).conjTranspose *
      CommutatorSelection.tangentGenerator first second = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CommutatorSelection.tangentGenerator, CommutatorSelection.pairBlock,
      first, second, Matrix.mul_apply, Matrix.trace, Matrix.diag,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]

private theorem admitted_ch2_quarter_with_changing_state :
    (0 : ℕ) + 2 = 2 ∧ changingCH2Domain.Transition 0 1 ∧ (0 : ℤ) ≠ 1 := by
  have hselected := Drk.FPL.RecursiveDefectSelection.dimension_two_of_admitted_quarter_test
    changingCH2Proposal changingCH2Domain changingCH2Branch false 0
    (fun k => k) first second 1 (by norm_num)
    (s := 0) (next := 1) (k := ch2Kernel) trivial 0 rfl
    (fun _ _ _ _ => rfl)
    (fun z w _ _ => (KernelSectionTransport.kernel_unitary_invariant false 3 _
      quarter_unitary z w).symm)
  exact ⟨hselected, ⟨trivial, rfl, trivial⟩, by decide⟩

#print axioms Drk.FPL.RecursiveDefectSelection.readout_defect_excludes_exact
#print axioms Drk.FPL.RecursiveDefectSelection.output_defect_excludes_admission
#print axioms Drk.FPL.RecursiveDefectSelection.future_output_defect_excludes_admission
#print axioms Drk.FPL.RecursiveDefectSelection.unavoidable_defect_excludes_branch
#print axioms Drk.FPL.RecursiveDefectSelection.future_parts_failure_excludes_admission
#print axioms Drk.FPL.RecursiveDefectSelection.parts_constraints_of_admitted_future_output
#print axioms Drk.FPL.RecursiveDefectSelection.higher_dimension_future_local_defect
#print axioms Drk.FPL.RecursiveDefectSelection.dimension_two_of_admitted_future_test
#print axioms Drk.FPL.RecursiveDefectSelection.dimension_two_of_admitted_quarter_test
#print axioms changing_branch_with_unadmitted_defect
#print axioms admitted_ch2_quarter_with_changing_state

end Drk.Audit.RecursiveDefectSelection
