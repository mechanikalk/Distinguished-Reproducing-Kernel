import Drk.Papers.NoFreeParameters.RecursiveBoundaryCarrierConnection

#print axioms Drk.FPL.RecursiveBoundaryCarrierConnection.specified_marker_horizontal
#print axioms Drk.FPL.RecursiveBoundaryCarrierConnection.realized_recursive_carriers
#print axioms Drk.FPL.RecursiveBoundaryCarrierConnection.realized_recursive_primitive_readout
#print axioms Drk.FPL.RecursiveBoundaryCarrierConnection.specified_history_carriers
#print axioms Drk.FPL.RecursiveBoundaryCarrierConnection.realized_admitted_history
#print axioms Drk.FPL.RecursiveBoundaryCarrierConnection.actual_admitted_history

open Drk.FPL Drk.DRK Filter GlobalReturnSuccessor IntrinsicPhaseSuccessor
open GeneratedSectionPresentations ProducedPrimitivePresentationTransport
open scoped ActualStateTopology

-- The actual recursively evaluated marker, rather than an independently
-- supplied line, identifies the geometric primitive carrier at every event.
example (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact (Option Index)))
    (hreal : Analytic.Realizes (presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (n : ℕ) :
    lineReadout (KernelJetCarrier.kernel compact 3,
        (P.successor^[n + 1]) (ActualBoundaryMarker.enrich s)) =
      ActualPrimitiveCarrierIdentification.boundaryResponse
        (((gluedProposal compact Index).successor^[n]) s) :=
  RecursiveBoundaryCarrierConnection.realized_recursive_primitive_readout P hreal hs n
