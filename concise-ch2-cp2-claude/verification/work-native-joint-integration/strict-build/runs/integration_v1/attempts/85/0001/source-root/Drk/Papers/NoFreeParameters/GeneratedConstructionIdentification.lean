import Drk.Papers.DistinguishedReproducingKernel.EvaluatedConstruction
import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations
import Drk.Papers.NoFreeParameters.ActualStateTopology
import Drk.Papers.NoFreeParameters.ConstructedUniqueness

/-!
Construct the implemented action from its evaluated sections and unique limits.

The construction data supply the carried kernel and the finite evaluation rule,
not an independently chosen action. The resulting partial action is identified
with the existing complete successor by the already calculated finite expansion
identity. This is an instance of the evaluated-action constructor, not a
classification of all possible evaluation rules.

For any proposal realizing these same presentations, its complete action and
successor history agree with the calculated construction. Realization alone
does not identify independently supplied `kernel` or `properlyCarries` fields;
the equality of complete proposals below uses the constructor's own metadata.
-/

noncomputable section
namespace Drk.FPL.GeneratedConstructionIdentification

open Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open GeneratedSectionPresentations ReproductiveSpecificationSymmetry
open scoped ActualStateTopology

/-- The finite evaluator consumes the kernel read from the same state. Its
action is subsequently constructed from common limits, not supplied here. -/
-- Review role: BRIDGE | GeneratedConstructionIdentification.construction
def construction (compact : Bool) (Index : Type*) :
    DRK.EvaluatedConstruction.Data Kernel (State compact Index) ℕ where
  kernel := (gluedProposal compact Index).kernel
  kernel_ne_zero := (gluedProposal compact Index).kernel_ne_zero
  kernelIn := fun s => s.kernelIn
  properlyCarries := (gluedProposal compact Index).properlyCarries
  carried := fun h => h.1
  presentation := Presentation
  nonempty := (presentations compact Index).nonempty
  evaluate := fun K s p _ => value { s with kernelIn := K } p

/-- Both kernel components are evaluated from the supplied internal kernel,
using the same state-generated coordinate return as the section content. -/
-- Review role: BRIDGE | GeneratedConstructionIdentification.evaluated_kernel_components
theorem evaluated_kernel_components (compact : Bool) (Index : Type*)
    (K : Kernel) (s : State compact Index) (p : Presentation s) (j : ℕ) :
    ((construction compact Index).evaluate K s p j).1 =
        (fun z w => K ((stateGenerator s).mulVec z) ((stateGenerator s).mulVec w)) ∧
      ((construction compact Index).evaluate K s p j).2.kernelIn =
        (fun z w => K ((stateGenerator s).mulVec z) ((stateGenerator s).mulVec w)) := by
  exact ⟨rfl, rfl⟩

/-- Reading the internal kernel recovers exactly the previously calculated
finite section evaluations, with every indexed section retained. -/
-- Review role: BRIDGE | GeneratedConstructionIdentification.presentations_eq
theorem presentations_eq (compact : Bool) (Index : Type*) :
    (construction compact Index).presentations = presentations compact Index := rfl

/-- The unique-limit constructor computes the same complete proposal. -/
-- Review role: MAIN | GeneratedConstructionIdentification.proposal_eq_actual
theorem proposal_eq_actual (compact : Bool) (Index : Type*) :
    (construction compact Index).proposal atTop = gluedProposal compact Index := by
  apply Eq.symm
  apply DRK.EvaluatedConstruction.Data.proposal_eq_of_realizes
    (construction compact Index) atTop (gluedProposal compact Index)
  · rw [presentations_eq]
    exact presentations_realize compact Index
  · rfl
  · rfl

/-- The calculated evaluated construction has the existing nonempty recursive
branch. There is no separate equation identifying its chosen action. -/
-- Review role: MAIN | GeneratedConstructionIdentification.reproductive_branch
theorem reproductive_branch (compact : Bool) (Index : Type*) :
    ∃ D : ((construction compact Index).proposal atTop).AdmittedDomain,
      D.ReproductiveBranch := by
  rw [proposal_eq_actual]
  exact ⟨gluedDomain compact Index, glued_branch compact Index⟩

section Realization

variable {compact : Bool} {Index : Type*}
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (presentations compact Index) atTop P)

include hreal

/-- A realization of the evaluated presentations cannot choose a different
whole output, even away from the admitted branch. -/
-- Review role: MAIN | GeneratedConstructionIdentification.action_eq_actual
theorem action_eq_actual : P.action = (gluedProposal compact Index).action := by
  have h := DRK.EvaluatedConstruction.Data.action_eq_of_realizes
    (construction compact Index) atTop P (by simpa [presentations_eq] using hreal)
  rw [proposal_eq_actual] at h
  exact h

/-- The actual complete reproductive specification is obtained from the
calculated evaluator on its admitted inputs, rather than supplied to P. -/
-- Review role: MAIN | GeneratedConstructionIdentification.specification_of_output
theorem specification_of_output {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {y : Kernel × State compact Index}
    (hy : P.action s = some y) : Specification s y := by
  apply (specification_iff_actual_output s y).mpr
  exact ⟨hs, by simpa only [action_eq_actual P hreal] using hy⟩

/-- The successor, extracted from the complete output, is fixed by evaluation. -/
-- Review role: BRIDGE | GeneratedConstructionIdentification.successor_eq_actual
theorem successor_eq_actual : P.successor = (gluedProposal compact Index).successor := by
  funext s
  simp only [DRK.ClosureProposal.successor, action_eq_actual P hreal]

/-- The same evaluated action governs every event in its history. -/
-- Review role: MAIN | GeneratedConstructionIdentification.iterates_eq_actual
theorem iterates_eq_actual (s : State compact Index) (n : ℕ) :
    (P.successor^[n]) s = ((gluedProposal compact Index).successor^[n]) s := by
  rw [successor_eq_actual P hreal]

/-- A history starting in the constructed admitted domain satisfies the full
specification at every step, including renewed carriage and exact kernel return. -/
-- Review role: MAIN | GeneratedConstructionIdentification.iterates_specification
theorem iterates_specification {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (n : ℕ) :
    Specification ((P.successor^[n]) s)
      (KernelJetCarrier.kernel compact 3, (P.successor^[n + 1]) s) := by
  rw [iterates_eq_actual P hreal, iterates_eq_actual P hreal]
  apply (specification_iff_actual_output _ _).mpr
  exact ⟨DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs n,
    DRK.RecursiveResponse.orbit_output (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs n⟩

/-- The uniquely specified history agrees with the iterates of any realization
of these finite evaluations. Both state and returned-kernel sequences agree. -/
-- Review role: MAIN | GeneratedConstructionIdentification.history_identification
theorem history_identification {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (history : ℕ → State compact Index) (returned : ℕ → Kernel)
    (hzero : history 0 = s)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1))) :
    history = (fun n => (P.successor^[n]) s) ∧
      returned = fun _ => KernelJetCarrier.kernel compact 3 := by
  apply ConstructedUniqueness.histories_unique history
    (fun n => (P.successor^[n]) s) returned (fun _ => KernelJetCarrier.kernel compact 3)
  · simpa using hzero
  · exact hstep
  · exact iterates_specification P hreal hs

end Realization

end Drk.FPL.GeneratedConstructionIdentification
