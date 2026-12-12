import Drk.Papers.NoFreeParameters.KernelMixedResponse

-- Actual derivatives of both signed kernels, in arbitrary finite dimension.
#print axioms Drk.FPL.KernelMixedResponse.kernel_label_derivative
#print axioms Drk.FPL.KernelMixedResponse.kernel_mixed_derivative

-- The scalar-dyad operator is the actual mixed derivative, not a supplied ansatz.
#print axioms Drk.FPL.KernelMixedResponse.kernel_mixed_operator
#print axioms Drk.FPL.KernelMixedResponse.scalarDyad_selfPart
#print axioms Drk.FPL.KernelMixedResponse.scalarDyad_skewPart
#print axioms Drk.FPL.KernelMixedResponse.scalarDyad_skew_generator
#print axioms Drk.FPL.KernelMixedResponse.scalarDyad_skew_generator_iff
#print axioms Drk.FPL.KernelMixedResponse.scalarDyad_quadratic
#print axioms Drk.FPL.KernelMixedResponse.kernel_mixed_skew_generator
#print axioms Drk.FPL.KernelMixedResponse.kernel_central_coefficient
#print axioms Drk.FPL.KernelMixedResponse.mixed_transport_of_kernel_return
