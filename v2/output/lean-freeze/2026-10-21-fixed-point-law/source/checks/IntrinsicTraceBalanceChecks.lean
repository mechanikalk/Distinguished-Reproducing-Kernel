import Drk.Papers.NoFreeParameters.IntrinsicTraceBalance

open Drk.FPL Drk.FPL.IntrinsicTraceBalance

-- No trace equation is supplied even for a completely general CH2 pair.
example (u v : Fin 2 → ℂ)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = (-1 : ℂ) • 1) :
    (CommutatorSelection.tangentGenerator u v).trace = 0 :=
  trace_zero_of_quadratic (m := 0) u v (-1) (by norm_num) hquad

-- The conclusion is equality with the pair block, never an initial convention
-- that drops the intrinsic distinguished-line correction.
example (u v : Fin 2 → ℂ)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = (-1 : ℂ) • 1) :
    CommutatorSelection.tangentGenerator u v = CommutatorSelection.pairBlock u v :=
  generator_eq_pairBlock_of_quadratic (m := 0) u v (-1) (by norm_num) hquad

#print axioms trace_zero_of_quadratic
#print axioms pair_trace_zero_of_quadratic
#print axioms generator_eq_pairBlock_of_quadratic
#print axioms trace_balance_of_twoTerm_unitary
#print axioms trace_balance_of_local_kernel_return
#print axioms determinant_one_of_twoTerm_unitary
#print axioms determinant_one_of_local_kernel_return
