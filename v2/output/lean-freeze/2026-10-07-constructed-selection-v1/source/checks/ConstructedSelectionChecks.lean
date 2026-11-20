import Drk.Papers.NoFreeParameters.ConstructedSelection

noncomputable section
open Drk.FPL.ConstructedSelection Drk.FPL.GlobalReturnSelection

#print axioms dimension_two_of_exact_event
#print axioms reproductive_branch_iff_dimension_two
#print axioms implemented_recursive_evaluation_certificate
#print axioms implemented_history_eq_selected_sector

-- Every higher member is excluded, on either canonical sign, for every
-- choice of carried content and successor map in this construction.
example (compact : Bool) (m : ℕ) {State : Type*} (u v : Coordinate (m + 1))
    (kernelIn : State → Kernel (m + 1)) (extra : State → Prop) (next : State → State)
    {s t : State}
    (hcarry : (proposal compact (m + 1) u v kernelIn extra next).properlyCarries
      (proposal compact (m + 1) u v kernelIn extra next).kernel s) :
    (proposal compact (m + 1) u v kernelIn extra next).action s ≠
      some ((proposal compact (m + 1) u v kernelIn extra next).kernel, t) := by
  intro hout
  have := dimension_two_of_exact_event compact (m + 1) u v kernelIn extra next hcarry hout
  omega

-- The reverse implication constructs a branch; it does not request one.
-- This works uniformly for the CH2 and CP2 signs.
example (compact : Bool) :
    ∃ (State : Type) (u v : Coordinate 0) (kernelIn : State → Kernel 0)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact 0 u v kernelIn extra next).AdmittedDomain),
        D.ReproductiveBranch :=
  (reproductive_branch_iff_dimension_two compact 0).mpr rfl
