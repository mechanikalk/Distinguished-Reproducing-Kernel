import Drk.Papers.NoFreeParameters.KernelSectionTransport
import Drk.Papers.NoFreeParameters.CommutatorSelection
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Skew-adjointness of the same pair-generated tangent return. -/
noncomputable section
namespace Drk.FPL.KernelJetGenerator
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private theorem pairBlock_skew (u v : n → ℂ) :
    (CommutatorSelection.pairBlock u v).conjTranspose =
      -CommutatorSelection.pairBlock u v := by
  ext i j
  simp [CommutatorSelection.pairBlock, Matrix.conjTranspose_apply, mul_comm]

/-- Skewness of the chosen geometric bracket is calculated, not requested. -/
-- Review role: SUPPORT | KernelJetGenerator.tangentGenerator_skew
theorem tangentGenerator_skew (u v : n → ℂ) :
    (CommutatorSelection.tangentGenerator u v).conjTranspose =
      -CommutatorSelection.tangentGenerator u v := by
  have ht : star (CommutatorSelection.pairBlock u v).trace =
      -(CommutatorSelection.pairBlock u v).trace := by
    rw [← Matrix.trace_conjTranspose, pairBlock_skew, Matrix.trace_neg]
  simp [CommutatorSelection.tangentGenerator, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, pairBlock_skew, ht, add_comm]

end Drk.FPL.KernelJetGenerator
