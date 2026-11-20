import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations

/-! Identify the same successor from the generated presentation limits. -/
noncomputable section
namespace Drk.FPL.ActualPresentationOperator
open Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier KernelSectionTransport GeneratedSectionPresentations

section Actual

variable {compact : Bool} {Index : Type*}
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (presentations compact Index) atTop P)

include hreal

/-- Limit identification gives equality with this SAME constructed successor,
without assuming linearity or continuity of the candidate action. -/
-- Review role: BRIDGE | ActualPresentationOperator.successor_of_generated_limits
theorem successor_of_generated_limits (s : State compact Index) :
    P.successor s = (gluedProposal compact Index).successor s := by
  have hout : (gluedProposal compact Index).action s =
      some (gluedKernel compact Index s, (gluedProposal compact Index).successor s) := rfl
  exact P.successor_of_output ((hreal _ _).mpr
    (((presentations_realize compact Index) _ _).mp hout))

end Actual

end Drk.FPL.ActualPresentationOperator
