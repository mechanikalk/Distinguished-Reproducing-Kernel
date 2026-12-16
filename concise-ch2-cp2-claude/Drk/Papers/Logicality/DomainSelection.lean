import Drk.Papers.Logicality.History
import Drk.Papers.NoFreeParameters.ConstructedSelection

/-! Preserve the RECENT reproduction-based selection results. These theorems
range over the actual dimension-variable shared-return constructor, with the
original unit-anchor and same-generator trace certificates. They are not a
constructor from arbitrary predicates into Logicality.Datum. The implemented
whole-state history is identified with this selected construction family. -/

noncomputable section
namespace Drk.Logicality.DomainSelection

open Drk.FPL.GlobalReturnSelection Drk.FPL.CommutatorSelection

-- Review role: BRIDGE | Logicality.DomainSelection.admission_iff_dimension_two
theorem admission_iff_dimension_two (compact : Bool) (m : ℕ) :
    (∃ (State : Type) (u v : Coordinate m) (kernelIn : State → Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧
        (tangentGenerator u v).trace = 0 ∧ ∃ s, D.admitted s) ↔ m = 2 :=
  Drk.FPL.ConstructedSelection.unit_trace_admission_iff_dimension_two compact m

-- Review role: BRIDGE | Logicality.DomainSelection.branch_iff_dimension_two
theorem branch_iff_dimension_two (compact : Bool) (m : ℕ) :
    (∃ (State : Type) (u v : Coordinate m) (kernelIn : State → Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧
        (tangentGenerator u v).trace = 0 ∧ D.ReproductiveBranch) ↔ m = 2 :=
  Drk.FPL.ConstructedSelection.unit_trace_branch_iff_dimension_two compact m

/-- This connects the complete Logicality history, including every section,
to the very constructor quantified over in the selection proof. -/
theorem history_in_selected_family (D : Datum) {s : D.State}
    (hs : D.Admissible s) (n : ℕ) :
    D.orbit n s =
      ((proposal D.compact 2 s.direction
        (Drk.FPL.CarriedAnchorFrame.companion s.phase s.direction)
        Drk.FPL.GlobalReturnSuccessor.State.kernelIn
        Drk.FPL.GlobalReturnSuccessor.ValidFrame
        (Drk.FPL.GlobalReturnSuccessor.step D.compact D.Index s.phase s.direction)).successor^[n]) s :=
  Drk.FPL.ConstructedSelection.implemented_history_eq_selected_sector
    D.compact D.Index s ((D.admissible_iff s).mp hs) n

end Drk.Logicality.DomainSelection
