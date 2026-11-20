import Drk.Papers.NoFreeParameters.ActualPrimitiveCarrierIdentification

noncomputable section
open Drk.FPL ActualPrimitiveCarrierIdentification
open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ProducedBoundaryResponse ActualPhaseResponseLine ActualGeneratorSector
open ActualBoundaryJetDescent ActualPrimitiveContraction
open GeneratedSectionPresentations ActualBoundaryMarker ProducedPrimitivePresentationTransport
open Filter Topology

-- The input premise is actual admission; no equality, rank, single-channel,
-- or whole-state derivative-image containment is supplied.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    (SphereTangent (producedAnchor s) v ∧
      ∀ w, actualJet s w = 0 → realPairing v w = 0) ↔ v ∈ responseLine s := by
  rw [← mem_boundaryResponse, boundaryResponse_eq_responseLine hs]

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    boundaryResponse s = BoundaryLeviLayer.generatedLayer (producedAnchor s) ∧
      Module.finrank ℝ (boundaryResponse s) = 1 ∧
      Exhaustion.SingleChannel (boundaryResponse s) :=
  ⟨boundaryResponse_eq_generatedLayer hs, boundaryResponse_rank_one hs,
    boundaryResponse_singleChannel hs⟩

section Limits
variable {compact : Bool} {Index : Type*}
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]

-- This uses the produced limit of the SAME evaluated family.
example {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y) :
    boundaryResponse s = lineReadout y := boundaryResponse_eq_lineReadout_of_limit hs hlim

example (P : Drk.DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : Drk.DRK.Analytic.Realizes (presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {y : Kernel × State compact (Option Index)} (hout : P.action (enrich s) = some y) :
    boundaryResponse s = lineReadout y := boundaryResponse_eq_lineReadout_of_output P hreal hs hout

end Limits

#print axioms boundaryResponse
#print axioms mem_boundaryResponse
#print axioms boundaryResponse_eq_primitiveSpan
#print axioms boundaryResponse_eq_responseLine
#print axioms boundaryResponse_eq_generatedLayer
#print axioms boundaryResponse_rank_one
#print axioms boundaryResponse_singleChannel
#print axioms boundaryResponse_eq_lineReadout_of_limit
#print axioms boundaryResponse_eq_lineReadout_of_output
