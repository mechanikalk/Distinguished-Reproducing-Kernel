import Drk.Papers.NoFreeParameters.QuadraticCommutatorSelection

open Drk.FPL.QuadraticCommutatorSelection

#print axioms det_ne_zero_of_shifted_quadratic
#print axioms dimension_le_two
#print axioms dimension_two
#print axioms dimension_two_of_represented_return
#print axioms dimension_two_of_intertwined_return

-- Reduced-algebra diagnostic only: the nonzero quadratic does not exclude
-- dimension one. This example is not asserted to realize the DRK datum.
example :
    let q := Drk.FPL.CommutatorSelection.tangentGenerator
      (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => -Complex.I / 2)
    q * q = (-4 : ℂ) • 1 := by
  dsimp
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Drk.FPL.CommutatorSelection.tangentGenerator,
    Drk.FPL.CommutatorSelection.pairBlock, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_succ]
  ring_nf
  norm_num

-- In contrast, no single-commutator generator on the full four-dimensional
-- carrier can satisfy this nonzero quadratic, with arbitrary defining vectors.
example (u v : Fin 4 → ℂ)
    (hquad : Drk.FPL.CommutatorSelection.tangentGenerator u v *
      Drk.FPL.CommutatorSelection.tangentGenerator u v = (-1 : ℂ) • 1) : False := by
  have hdim := dimension_le_two u v (-1) (by norm_num) hquad
  norm_num at hdim
