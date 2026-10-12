import Drk.Papers.NoFreeParameters.ProducedPrimitivePresentationTransport

open Drk.FPL ProducedPrimitivePresentationTransport ActualPrimitiveContraction
open GlobalReturnSuccessor IntrinsicPhaseSuccessor GeneratedSectionPresentations
open ProducedBoundaryResponse ActualBoundaryMarker ActualGeneratorSector KernelJetCarrier
open Filter Topology

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (p : Presentation (enrich s)) :
    primitiveReadout (value (enrich s) p) = primitiveVector s :=
  primitiveReadout_value hs p

section Limits
variable {compact : Bool} {Index : Type*}
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]

example {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y) :
    lineReadout y = BoundaryLeviLayer.generatedLayer (producedAnchor s) ∧
      Module.finrank ℝ (lineReadout y) = 1 := lineReadout_of_limit hs hlim

example {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x z, realPairing (U x) (U z) = realPairing x z)
    (hkernel : ∀ x z, kernel compact 3 (U x) (U z) = kernel compact 3 x z)
    (hq : U (producedAnchor s) = producedAnchor t)
    {y z : Kernel × State compact (Option Index)}
    (hy : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (hz : (presentations compact (Option Index)).StableAt atTop (enrich t) z) :
    U (primitiveReadout y) = primitiveReadout z :=
  primitiveReadout_transport_real_of_limits hs ht U hmetric hkernel hq hy hz

example (P : Drk.DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : Drk.DRK.Analytic.Realizes (presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {y : Kernel × State compact (Option Index)} (hout : P.action (enrich s) = some y) :
    primitiveReadout y = primitiveVector s :=
  primitiveReadout_of_realized_output P hreal hs hout

example (P : Drk.DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : Drk.DRK.Analytic.Realizes (presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (m : ℕ) :
    primitiveReadout (kernel compact 3, (P.successor^[m + 1]) (enrich s)) =
      primitiveVector (((gluedProposal compact Index).successor^[m]) s) :=
  recursive_primitiveReadout P hreal hs m

end Limits

#print axioms markerReadout_value
#print axioms primitiveReadout_value
#print axioms primitiveReadout_stage_transport
#print axioms primitiveReadout_of_limit
#print axioms lineReadout_of_limit
#print axioms primitiveReadout_transport_of_limits
#print axioms primitiveReadout_descends_of_limits
#print axioms primitiveReadout_of_realized_output
#print axioms primitiveReadout_transport_real_of_limits
#print axioms lineReadout_preserved_real_of_limit
#print axioms recursive_primitiveReadout
