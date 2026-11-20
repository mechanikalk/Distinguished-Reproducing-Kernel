import Drk.Papers.NoFreeParameters.GeneratedConstructionIdentification

open Drk.FPL.GeneratedConstructionIdentification

#print axioms evaluated_kernel_components
#print axioms presentations_eq
#print axioms proposal_eq_actual
#print axioms reproductive_branch
#print axioms action_eq_actual
#print axioms specification_of_output
#print axioms successor_eq_actual
#print axioms iterates_eq_actual
#print axioms iterates_specification
#print axioms history_identification

open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open scoped Drk.FPL.ActualStateTopology

example {compact : Bool} {Index : Type*}
    (P : Drk.DRK.ClosureProposal Kernel (State compact Index))
    (hreal : Drk.DRK.Analytic.Realizes
      (Drk.FPL.GeneratedSectionPresentations.presentations compact Index) Filter.atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    Drk.FPL.ReproductiveSpecificationSymmetry.Specification s
      (Drk.FPL.KernelJetCarrier.kernel compact 3, P.successor s) := by
  simpa using iterates_specification P hreal hs 0
