import Concise.NativeAdjointKernelCore
import Concise.NativeKernelReturnMeaning

/-! The accepted adjoint identity has the source kernel's complete two-point
meaning for an arbitrary complex matrix, including its singular inverse values. -/
noncomputable section
namespace Concise.NativeAdjointKernelMeaning
open NativeGeometryCore NativeGeometrySemantics NativeKernelReturnCore
open NativeKernelReturnMeaning NativeAdjointKernelCore

theorem eval_movedLabel (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : Fin 2 → ℂ) :
    evalTerm (valuation U z w) movedLabel =
      Drk.FPL.KernelJetCarrier.overlap z (U.mulVec w) := by
  simp [movedLabel, NativeKernelReturnCore.overlap, mul0, mul1, u00, u01, u10, u11,
    z0, z1, w0, w1, evalTerm, valuation, Drk.FPL.KernelJetCarrier.overlap,
    Fin.sum_univ_two, Matrix.mulVec, dotProduct]

theorem eval_movedArgument (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : Fin 2 → ℂ) :
    evalTerm (valuation U z w) movedArgument =
      Drk.FPL.KernelJetCarrier.overlap (U.conjTranspose.mulVec z) w := by
  simp [movedArgument, NativeKernelReturnCore.overlap, adjoint0, adjoint1,
    u00, u01, u10, u11, z0, z1, w0, w1, evalTerm, valuation,
    Drk.FPL.KernelJetCarrier.overlap, Fin.sum_univ_two, Matrix.mulVec,
    Matrix.conjTranspose_apply, dotProduct]

theorem kernel_of_accepted (compact : Bool) (proof : NativeEqualityCore.Proof)
    (h : NativeEqualityCore.check [] [] proof
      (NativeEqualityCore.kernel compact movedLabel)
      (NativeEqualityCore.kernel compact movedArgument) = true)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : Fin 2 → ℂ) :
    Drk.FPL.KernelJetCarrier.kernel compact 3 z (U.mulVec w) =
      Drk.FPL.KernelJetCarrier.kernel compact 3 (U.conjTranspose.mulVec z) w := by
  have he := NativeEqualitySemantics.check_sound (valuation U z w) [] [] proof
    (NativeEqualityCore.kernel compact movedLabel)
    (NativeEqualityCore.kernel compact movedArgument)
    (by intro t ht; cases ht) (by intro e he; cases he) h
  rw [NativeEqualitySemantics.eval_kernel, NativeEqualitySemantics.eval_kernel,
    eval_movedLabel, eval_movedArgument] at he
  exact he

theorem kernel_adjoint (compact : Bool) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (z w : Fin 2 → ℂ) :
    Drk.FPL.KernelJetCarrier.kernel compact 3 z (U.mulVec w) =
      Drk.FPL.KernelJetCarrier.kernel compact 3 (U.conjTranspose.mulVec z) w :=
  kernel_of_accepted compact (NativeAdjointKernelCore.certificate compact)
    (NativeAdjointKernelCore.kernel_accepted compact) U z w

end Concise.NativeAdjointKernelMeaning
