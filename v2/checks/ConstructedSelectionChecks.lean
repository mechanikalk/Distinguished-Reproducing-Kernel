import Drk.Papers.NoFreeParameters.ConstructedSelection

noncomputable section
open Drk.FPL.ConstructedSelection Drk.FPL.GlobalReturnSelection

#print axioms dimension_le_two_of_exact_event
#print axioms dimension_two_of_exact_event
#print axioms reproductive_branch_iff_dimension_two
#print axioms unit_trace_branch_iff_dimension_two
#print axioms unit_trace_admission_iff_dimension_two
#print axioms implemented_recursive_evaluation_certificate
#print axioms implemented_history_eq_selected_sector

-- Every higher member is excluded, on either canonical sign, for every
-- choice of carried content and successor map in this construction.
example (compact : Bool) (m : ℕ) (hm : 2 < m) {State : Type*} (u v : Coordinate m)
    (kernelIn : State → Kernel m) (extra : State → Prop) (next : State → State)
    {s t : State}
    (hcarry : (proposal compact m u v kernelIn extra next).properlyCarries
      (proposal compact m u v kernelIn extra next).kernel s) :
    (proposal compact m u v kernelIn extra next).action s ≠
      some ((proposal compact m u v kernelIn extra next).kernel, t) := by
  intro hout
  have := dimension_le_two_of_exact_event compact m u v kernelIn extra next hcarry hout
  omega

-- The reverse implication constructs a branch; it does not request one.
-- This works uniformly for the CH2 and CP2 signs.
example (compact : Bool) :
    ∃ (State : Type) (u v : Coordinate 2) (kernelIn : State → Kernel 2)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact 2 u v kernelIn extra next).AdmittedDomain),
        D.ReproductiveBranch :=
  (reproductive_branch_iff_dimension_two compact 2 (by omega)).mpr rfl

-- The all-dimension endpoint does not conceal m≥2 in its type or hypotheses.
example (compact : Bool) (m : ℕ) (hm : m ≠ 2) :
    ¬ ∃ (State : Type) (u v : Coordinate m) (kernelIn : State → Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧
        (Drk.FPL.CommutatorSelection.tangentGenerator u v).trace = 0 ∧
        D.ReproductiveBranch := by
  intro h
  exact hm ((unit_trace_branch_iff_dimension_two compact m).mp h)

-- Prior production alone rules out admission away from dimension two.
-- Forward continuation is not an extra premise of the exclusion.
example (compact : Bool) (m : ℕ) (hm : m ≠ 2) :
    ¬ ∃ (State : Type) (u v : Coordinate m) (kernelIn : State → Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧
        (Drk.FPL.CommutatorSelection.tangentGenerator u v).trace = 0 ∧
        ∃ s, D.admitted s := by
  intro h
  exact hm ((unit_trace_admission_iff_dimension_two compact m).mp h)
