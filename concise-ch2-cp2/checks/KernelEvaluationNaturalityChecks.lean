import Drk.Papers.NoFreeParameters.KernelEvaluationNaturality

/-!
Audit all evaluated-naturality results. The finite readout endpoint uses the
same A,l,P. The matrix endpoint recovers conjugacy from represented section
limits, never from a prescribed F formula or an hconj premise. The integral
endpoints transfer integrability and keep the same measure prescription.
-/

open Drk.FPL.KernelEvaluationNaturality

#print axioms Finite.pullback_at_transported_point
#print axioms Finite.evaluate_at_transported_point
#print axioms Finite.evaluate_covariant
#print axioms Finite.kernelWeights_invariant
#print axioms Finite.evaluate_kernel_weights_covariant
#print axioms Finite.stage_covariant
#print axioms Finite.limits_covariant
#print axioms Finite.fixed_input_fixed_output
#print axioms Finite.actual_readout_covariant
#print axioms Finite.label_actions_intertwine_of_limits
#print axioms Integral.evaluate_natural
#print axioms Integral.integrable_natural_iff
#print axioms Integral.evaluate_natural_wellposed
#print axioms Integral.evaluate_transport
#print axioms Integral.iterate_evaluate_transport
#print axioms Integral.evaluate_transported_section
#print axioms Integral.evaluate_natural_for_kernel_measure
