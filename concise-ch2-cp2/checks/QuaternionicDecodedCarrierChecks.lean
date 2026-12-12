import Drk.Papers.NoFreeParameters.QuaternionicDecodedCarrier

noncomputable section
open Drk.FPL KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
  ProducedPhaseReconstruction QuaternionicDecodedCarrier

example (z : Vec) :
    jCarrier (Complex.I • z) = -Complex.I • jCarrier z ∧
      jCarrier (jCarrier z) = -z :=
  ⟨jCarrier_anticommutes_i z, jCarrier_square z⟩

example (compact : Bool) (w : Vec) :
    labelFromSection (kernelSection compact 3 (jCarrier w)) = jCarrier w :=
  decoded_jCarrier compact w

example (compact : Bool) :
    kernel compact 3 (jCarrier (![1 / 2, 0] : Vec))
        (jCarrier (![Complex.I / 2, 0] : Vec)) ≠
      kernel compact 3 (![1 / 2, 0] : Vec) (![Complex.I / 2, 0] : Vec) :=
  kernel_jCarrier_not_exact compact

#print axioms jCarrier_anticommutes_i
#print axioms jCarrier_square
#print axioms overlap_jCarrier
#print axioms real_metric_jCarrier
#print axioms kernel_jCarrier
#print axioms decoded_jCarrier
#print axioms jCarrier_moves_scalar_axis
#print axioms kernel_jCarrier_not_exact
