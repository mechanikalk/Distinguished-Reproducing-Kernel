import Drk.Papers.NoFreeParameters.MatrixBallProducedAnchor

open Drk.FPL.MatrixBallPairReturnAudit Drk.FPL.MatrixBallAnchorSymmetry
open Drk.FPL.MatrixBallProducedAnchor
open scoped ComplexOrder

-- A single produced-anchor fixedness equation is sufficient on both faces.
example (compact : Bool) (v : Tangent)
    (h : symmetry (pairAction u v u) = pairAction u v u) :
    ¬ (∀ Z W, ((1 : Tangent) - Z.conjTranspose * Z).PosDef →
      ((1 : Tangent) - W.conjTranspose * W).PosDef →
      kernel compact (pairAction u v Z) (pairAction u v W) = kernel compact Z W) :=
  no_interior_return_of_anchor_fixed compact v h

#print axioms pairAction_anchor
#print axioms pairAction_e22_zero_of_anchor_fixed
#print axioms pairAction_probe_zero_of_anchor_fixed
#print axioms no_interior_return_of_anchor_fixed
#print axioms no_return_of_unique_anchor_specification
#print axioms no_return_of_unique_output_specification
