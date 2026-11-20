import Drk.Papers.NoFreeParameters.RealPrimitiveCarrier

open Drk.FPL.RealPrimitiveCarrier

#print axioms mem_boundaryResponse
#print axioms boundaryResponse_eq_bot_of_tangent_vanishing
#print axioms radial_boundaryResponse_eq_bot
#print axioms boundaryResponse_eq_bot_of_radial
#print axioms no_nonzero_response_of_radial
#print axioms radial_carrier_eq_zero_primitiveLayer

-- No unit-anchor or positive-dimensional hypothesis is needed.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    boundaryResponse (0 : E) (radialJet 0 0) = ⊥ :=
  radial_boundaryResponse_eq_bot 0 0

-- The concrete compact and inverse cubic marker coefficients are accepted
-- independently, and neither requires a complex ambient scalar field.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : E) :
    boundaryResponse q (radialJet q (75 / 64)) = ⊥ ∧
      boundaryResponse q (radialJet q (64 / 27)) = ⊥ :=
  ⟨radial_boundaryResponse_eq_bot q _, radial_boundaryResponse_eq_bot q _⟩
