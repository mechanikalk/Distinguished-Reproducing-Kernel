import Drk.Papers.NoFreeParameters.ProductPairReturn

open Drk.FPL.ProductPairReturn

example (v : Carrier (Fin 1) (Fin 1)) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ x, signedProductAction 1 ((fun _ => 1), 0) v
      (signedProductAction 1 ((fun _ => 1), 0) v x) = c • x :=
  no_product_nonzero_quadratic_nonempty 1 (fun _ => 1) v c hc

example (v : Carrier (Fin 1) (Fin 1)) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ x, signedProductAction (-1) ((fun _ => 1), 0) v
      (signedProductAction (-1) ((fun _ => 1), 0) v x) = c • x :=
  no_product_nonzero_quadratic_nonempty (-1) (fun _ => 1) v c hc

#print axioms tangentGenerator_zero_left
#print axioms productAction_double_commutator
#print axioms productAction_axis_kills_second
#print axioms signedProductAction_axis_kills_second
#print axioms no_product_nonzero_quadratic
#print axioms no_product_nonzero_quadratic_nonempty
#print axioms oneDimensional_formula
#print axioms cp1_product_formula
#print axioms secondProbe_interior
#print axioms secondProbe_kernel_values
#print axioms no_cp1_kernel_return_on_bidisc
