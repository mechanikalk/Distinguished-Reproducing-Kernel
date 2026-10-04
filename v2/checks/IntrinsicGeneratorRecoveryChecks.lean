import Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecovery

open Drk.FPL

-- The trace contribution is retained even on a nonbalanced candidate:
-- A=diag(i,0), Q=diag(2i,i). Backwards recovery returns A, not Q.
private theorem nonbalanced_pairBlock :
    CommutatorSelection.pairBlock (![1, 0] : Fin 2 → ℂ)
      ![-Complex.I / 2, 0] = !![Complex.I, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CommutatorSelection.pairBlock]
  ring

example : IntrinsicGeneratorRecovery.traceReduced
    (CommutatorSelection.tangentGenerator (![1, 0] : Fin 2 → ℂ)
      ![-Complex.I / 2, 0]) = !![Complex.I, 0; 0, 0] := by
  rw [IntrinsicGeneratorRecovery.traceReduced_tangentGenerator, nonbalanced_pairBlock]

example : (CommutatorSelection.tangentGenerator (![1, 0] : Fin 2 → ℂ)
    ![-Complex.I / 2, 0]).trace = 3 * Complex.I := by
  rw [CommutatorSelection.tangent_trace, nonbalanced_pairBlock]
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

#print axioms Drk.FPL.IntrinsicGeneratorRecovery.traceReduced_trace
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.restore_traceReduced
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.traceReduced_injective
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.traceReduced_tangentGenerator
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.pairBlock_real_smul
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.tangentGenerator_real_smul
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.tangentGenerator_iff_traceReduced
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.traceReduced_smul
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.traceReduced_sub_scalar
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.recovered_pairBlock_formula
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.recovered_pairBlock_twoTerm
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.recovered_pairBlock_twoTerm_factored
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.twoTerm_iff_recovered_pairBlock
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.dimension_two_of_recovered_pairBlock
#print axioms Drk.FPL.IntrinsicGeneratorRecovery.dimension_two_of_return_block
