import Drk.Papers.NoFreeParameters.ActualBoundaryMarker

open Drk.FPL GlobalReturnSuccessor ActualBoundaryMarker IntrinsicPhaseSuccessor

-- The construction also handles an original state with no indexed sections.
example (s : State false Empty) :
    (((gluedProposal false (Option Empty)).successor (enrich s)).content none : Section) =
      KernelJetCarrier.kernelSection false 3
        ((1 / 2 : ℂ) • ProducedBoundaryResponse.producedAnchor s) := produced_content s

#print axioms retains_content
#print axioms admitted
#print axioms phase_curve
#print axioms transport
#print axioms successor
#print axioms produced_content
#print axioms iterate
