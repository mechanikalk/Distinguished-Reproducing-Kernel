import Drk.Papers.NoFreeParameters.QuaternionicPhaseEmbedding

open Drk.FPL.QuaternionicPhaseEmbedding
open Drk.FPL.QuaternionicPhaseCharacter

example (q : PhaseGroup) (x y : Vec) :
    gram (anchorTransport q x) (anchorTransport q y) = gram x y :=
  gram_preserved q x y

example (ζ : unitary ℂ) (z : Fin 2 → ℂ) :
    anchorTransport (circleEmbedding ζ) (complexVector z) =
      complexVector ((Drk.FPL.ActualPhaseCharacter.axisEmbedding ζ :
        Matrix (Fin 2) (Fin 2) ℂ).mulVec z) :=
  actual_axis_intertwining ζ z

example (x : Vec) :
    anchorTransport jPhase (anchorTransport iPhase (anchorTransport jPhase⁻¹ x)) =
      anchorTransport iPhase⁻¹ x := j_conjugates_quarter_action x

example : ¬ ∃ z : Fin 2 → ℂ,
    anchorTransport jPhase (complexVector (![0, 1] : Fin 2 → ℂ)) = complexVector z :=
  j_moves_complex_slice

#print axioms anchorTransport_one
#print axioms anchorTransport_mul
#print axioms anchorTransport_inverse
#print axioms anchor_fixed
#print axioms gram_preserved
#print axioms ofComplex_star
#print axioms actual_axis_intertwining
#print axioms gram_complexVector
#print axioms circleEmbedding_quarter
#print axioms iCircle_coe
#print axioms circleEmbedding_i
#print axioms j_conjugates_quarter_action
#print axioms j_moves_complex_slice
