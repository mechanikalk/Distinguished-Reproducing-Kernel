import Drk.Papers.NoFreeParameters.ProductReturnAdmission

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
