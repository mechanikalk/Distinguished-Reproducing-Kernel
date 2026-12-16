import Concise.NativeKernelReturnCore
import Concise.NativeEqualitySemantics
import Drk.Papers.NoFreeParameters.KernelJetCarrier
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Exact meaning of the checked kernel equality, including total inversion
at singular points. Only the unitary matrix premise is supplied here. -/
noncomputable section
namespace Concise.NativeKernelReturnMeaning
open NativeGeometryCore NativeGeometrySemantics NativeIdealSemantics
open NativeKernelReturnCore

def valuation (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : Fin 2 → ℂ) : Nat → ℂ
  | 0 => U 0 0
  | 1 => U 0 1
  | 2 => U 1 0
  | 3 => U 1 1
  | 4 => z 0
  | 5 => z 1
  | 6 => w 0
  | 7 => w 1
  | _ => 0

theorem premises_of_unitary (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (z w : Fin 2 → ℂ) :
    EqHolds (valuation U z w) premises := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hU
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hU
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hU
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hU
  simpa [EqHolds, premises, NativeKernelReturnCore.overlap, evalTerm,
    u00, u01, u10, u11, valuation, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, mul_comm] using And.intro h00 (And.intro h10 (And.intro h01 h11))

theorem eval_original (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : Fin 2 → ℂ) :
    evalTerm (valuation U z w) original = Drk.FPL.KernelJetCarrier.overlap z w := by
  simp [original, NativeKernelReturnCore.overlap, z0, z1, w0, w1, evalTerm, valuation,
    Drk.FPL.KernelJetCarrier.overlap, Fin.sum_univ_two]

theorem eval_returned (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : Fin 2 → ℂ) :
    evalTerm (valuation U z w) returned =
      Drk.FPL.KernelJetCarrier.overlap (U.mulVec z) (U.mulVec w) := by
  simp [returned, NativeKernelReturnCore.overlap, mul0, mul1, u00, u01, u10, u11,
    z0, z1, w0, w1, evalTerm, valuation, Drk.FPL.KernelJetCarrier.overlap,
    Fin.sum_univ_two, Matrix.mulVec, dotProduct]

theorem kernel_of_accepted (compact : Bool) (proof : NativeEqualityCore.Proof)
    (h : NativeEqualityCore.check [] premises proof
      (NativeEqualityCore.kernel compact returned) (NativeEqualityCore.kernel compact original) = true)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1) (z w : Fin 2 → ℂ) :
    Drk.FPL.KernelJetCarrier.kernel compact 3 (U.mulVec z) (U.mulVec w) =
      Drk.FPL.KernelJetCarrier.kernel compact 3 z w := by
  have he := NativeEqualitySemantics.check_sound (valuation U z w) [] premises proof
    (NativeEqualityCore.kernel compact returned) (NativeEqualityCore.kernel compact original)
    (by intro t ht; cases ht) (premises_of_unitary U hU z w) h
  rw [NativeEqualitySemantics.eval_kernel, NativeEqualitySemantics.eval_kernel,
    eval_returned, eval_original] at he
  exact he

theorem whole_kernel_of_accepted (compact : Bool) (proof : NativeEqualityCore.Proof)
    (h : NativeEqualityCore.check [] premises proof
      (NativeEqualityCore.kernel compact returned) (NativeEqualityCore.kernel compact original) = true)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1) :
    (fun z w => Drk.FPL.KernelJetCarrier.kernel compact 3 (U.mulVec z) (U.mulVec w)) =
      Drk.FPL.KernelJetCarrier.kernel compact 3 := by
  funext z w
  exact kernel_of_accepted compact proof h U hU z w

theorem whole_kernel (compact : Bool) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) :
    (fun z w => Drk.FPL.KernelJetCarrier.kernel compact 3 (U.mulVec z) (U.mulVec w)) =
      Drk.FPL.KernelJetCarrier.kernel compact 3 :=
  whole_kernel_of_accepted compact (certificate compact) (kernel_accepted compact) U hU

end Concise.NativeKernelReturnMeaning
