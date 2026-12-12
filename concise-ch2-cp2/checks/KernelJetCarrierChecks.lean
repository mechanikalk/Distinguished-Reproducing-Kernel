import Drk.Papers.NoFreeParameters.KernelJetCarrier

open Drk.FPL.KernelJetCarrier

-- Both signs are derivatives of the actual chart kernel, not a supplied jet law.
example (z v : Fin 2 → ℂ) :
    HasDerivAt (fun t : ℝ => kernel false 3 z (t • v)) (jet 3 v z) 0 :=
  kernel_first_derivative false 3 z v

example (z v : Fin 3 → ℂ) :
    HasDerivAt (fun t : ℝ => kernel true 4 z (t • v)) (jet 4 v z) 0 :=
  kernel_first_derivative true 4 z v

-- The faithful first carrier also exists in higher dimensions. Its construction
-- alone is not a dimension-two selection theorem.
example : Function.Injective (jetMap (n := Fin 4) 5) :=
  jetMap_injective 5 (by decide)

#print axioms kernel_origin
#print axioms jet_origin
#print axioms kernel_first_derivative
#print axioms jetMap_injective
