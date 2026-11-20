import Drk.Papers.NoFreeParameters.ProductPairReturn
import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelReturn

/-!
Apply the native product-pair obstruction to an actual whole-state proposal.
The state's own anchor, companion and common scale determine its return, and
the actual first output evaluates the SAME kernel carried by that state.
The maintained kernel is the degree-two compact/noncompact product kernel.

An admitted transition therefore supplies the exact kernel identity rejected
by ProductPairReturn at an axis anchor. No separate kernel-return, trace,
quadratic, symmetry or phase premise is needed for this application.

The scope of the admission condition is explicit. A reproductive branch
containing an admitted axis input is impossible. AdmittedDomain alone records
predecessors rather than forward closure, so it does not exclude an isolated
admitted axis input whose predecessor is nonaxial. If the constructor's anchor
is axial at EVERY state, the predecessor clause does exclude all admission.
The module does not claim that every product domain admits an axis input.
-/

noncomputable section
namespace Drk.FPL.ProductReturnAdmission

open Drk.DRK ProductPairReturn

-- Review role: SUPPORT | ProductReturnAdmission.Coordinate
abbrev Coordinate := Carrier (Fin 1) (Fin 1)

-- Review role: SUPPORT | ProductReturnAdmission.Kernel
abbrev Kernel := Coordinate → Coordinate → ℂ

-- Review role: SUPPORT | ProductReturnAdmission.kernel_ne_zero
theorem kernel_ne_zero (compact : Bool) : cp1Kernel compact ≠ 0 := by
  intro hzero
  have h := congrArg (fun K : Kernel => K 0 0) hzero
  cases compact <;>
    norm_num [cp1Kernel, KernelJetCarrier.kernel, KernelJetCarrier.overlap] at h

variable {State : Type*}

/-- All geometric ingredients may vary with the complete current state. -/
-- Review role: SUPPORT | ProductReturnAdmission.stateReturn
def stateReturn (anchor companion : State → Coordinate) (scale : State → ℂ)
    (s : State) (x : Coordinate) : Coordinate :=
  signedProductAction (scale s) (anchor s) (companion s) x

/-- This proposal computes its first output from the kernel actually carried
by the input; the remaining state evolves by the specified arbitrary next. -/
-- Review role: BRIDGE | ProductReturnAdmission.proposal
def proposal (compact : Bool) (kernelIn : State → Kernel) (extra : State → Prop)
    (anchor companion : State → Coordinate) (scale : State → ℂ) (next : State → State) :
    ClosureProposal Kernel State :=
  CarriedKernelReturn.proposal (cp1Kernel compact) (kernel_ne_zero compact)
    kernelIn extra (stateReturn anchor companion scale) next

variable (compact : Bool) (kernelIn : State → Kernel) (extra : State → Prop)
    (anchor companion : State → Coordinate) (scale : State → ℂ) (next : State → State)

-- Review role: BRIDGE | ProductReturnAdmission.actual_output
theorem actual_output (s : State) :
    (proposal compact kernelIn extra anchor companion scale next).action s =
      some (CarriedKernelReturn.returnedKernel kernelIn
        (stateReturn anchor companion scale) s, next s) := rfl

variable (D : (proposal compact kernelIn extra anchor companion scale next).AdmittedDomain)

/-- One actual transition supplies the forbidden exact return on both factors.
Only this input's anchor has to be axial; its companion remains unrestricted. -/
-- Review role: MAIN | ProductReturnAdmission.no_transition_at_axis
theorem no_transition_at_axis (s t : State) (haxis : (anchor s).2 = 0) :
    ¬ D.Transition s t := by
  intro htransition
  have ha : anchor s = ((anchor s).1, 0) := by
    exact Prod.ext rfl haxis
  apply no_cp1_kernel_return_on_bidisc compact (scale s) (anchor s).1 (companion s)
  intro z w _ _
  have he := CarriedKernelReturn.exact_return_of_transition
    (cp1Kernel compact) (kernel_ne_zero compact) kernelIn extra
    (stateReturn anchor companion scale) next D htransition z w
  dsimp only [stateReturn] at he
  rw [ha] at he
  exact he

-- Review role: MAIN | ProductReturnAdmission.no_reproduction_at_axis
theorem no_reproduction_at_axis (s : State) (haxis : (anchor s).2 = 0) :
    ¬ D.Reproduces s := by
  rintro ⟨t, ht⟩
  exact no_transition_at_axis compact kernelIn extra anchor companion scale next D s t haxis ht

/-- A surviving branch must exclude every axis input from its admitted set.
This necessary exclusion is a conclusion, not an assumed restriction. -/
-- Review role: MAIN | ProductReturnAdmission.axis_not_admitted_on_branch
theorem axis_not_admitted_on_branch (B : D.ReproductiveBranch)
    (s : State) (haxis : (anchor s).2 = 0) : ¬ D.admitted s := by
  intro hs
  exact no_reproduction_at_axis compact kernelIn extra anchor companion scale next D s haxis
    (B.continues hs)

/-- To exclude a whole proposed branch it suffices to supply one admitted
axis packet. No claim of axis admission for arbitrary domains is inserted. -/
-- Review role: MAIN | ProductReturnAdmission.no_reproductive_branch_containing_axis
theorem no_reproductive_branch_containing_axis
    (haxis : ∃ s, D.admitted s ∧ (anchor s).2 = 0) : ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs, ha⟩ := haxis
  exact axis_not_admitted_on_branch compact kernelIn extra anchor companion scale next D B s ha hs

/-- For a constructor whose entering anchor is always axial, prior production
already makes its admitted domain empty, without a forward-closure premise. -/
-- Review role: MAIN | ProductReturnAdmission.admitted_empty_of_all_axis
theorem admitted_empty_of_all_axis (haxis : ∀ s, (anchor s).2 = 0) (s : State) :
    ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact no_transition_at_axis compact kernelIn extra anchor companion scale next D p s (haxis p)
    ⟨hp, hout, hs⟩

end Drk.FPL.ProductReturnAdmission


open Drk.FPL.ProductReturnAdmission

example {State : Type*} (compact : Bool) (kernelIn : State → Kernel) (extra : State → Prop)
    (anchor companion : State → Coordinate) (scale : State → ℂ) (next : State → State)
    (D : (proposal compact kernelIn extra anchor companion scale next).AdmittedDomain)
    (haxis : ∃ s, D.admitted s ∧ (anchor s).2 = 0) : ¬ D.ReproductiveBranch :=
  no_reproductive_branch_containing_axis compact kernelIn extra anchor companion scale next D haxis

#print axioms kernel_ne_zero
#print axioms actual_output
#print axioms no_transition_at_axis
#print axioms no_reproduction_at_axis
#print axioms axis_not_admitted_on_branch
#print axioms no_reproductive_branch_containing_axis
#print axioms admitted_empty_of_all_axis