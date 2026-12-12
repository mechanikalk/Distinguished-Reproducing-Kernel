import Drk.Papers.NoFreeParameters.QuaternionicProducedLineTransport

open Drk.FPL.QuaternionicProducedLineTransport
open Drk.FPL.QuaternionicPhaseEmbedding
open Drk.FPL.QuaternionicGeneratorContraction
open Drk.FPL.QuaternionicPhaseCharacter

example (q : PhaseGroup) (v : Vec) :
    axisReadout (anchorTransport q v) = (q : Quaternion ℝ) * axisReadout v :=
  axisReadout_transport q v

example (z : ℂ) (hz : z ≠ 0) :
    jUnit * complexScalar z ∉ Set.range complexScalar :=
  j_moves_nonzero_scalar hz

example (z : ℂ) : scalarProjection (jUnit * complexScalar z) = 0 :=
  scalarProjection_j_mul z

example (z : ℂ) :
    jUnit * complexScalar z * star jUnit = complexScalar (star z) :=
  j_conjugates_complexScalar z

#print axioms scalarProjection_complexScalar
#print axioms complexScalar_injective
#print axioms complexScalar_nonzero
#print axioms axisReadout_phaseFromProduced
#print axioms actual_marker_readout
#print axioms actual_marker_nonzero
#print axioms axisReadout_transport
#print axioms scalar_line_preserved_iff
#print axioms nonzero_scalar_preserved_iff
#print axioms scalarProjection_j_mul
#print axioms j_moves_nonzero_scalar
#print axioms actual_marker_j_not_scalar
#print axioms j_conjugates_complexScalar
