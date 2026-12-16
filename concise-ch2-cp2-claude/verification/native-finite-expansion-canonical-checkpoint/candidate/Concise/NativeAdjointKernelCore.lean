import Concise.NativeKernelReturnCore

/-! Adjoint transfer is a polynomial identity before applying either kernel
branch. No unitary premise or denominator restriction is used. -/
namespace Concise.NativeAdjointKernelCore
open NativeGeometryCore NativeEqualityCore NativeKernelReturnCore

def adjoint0 (a b : Term) : Term := .add (.mul (.conj u00) a) (.mul (.conj u10) b)
def adjoint1 (a b : Term) : Term := .add (.mul (.conj u01) a) (.mul (.conj u11) b)
def movedLabel : Term := overlap z0 z1 (mul0 w0 w1) (mul1 w0 w1)
def movedArgument : Term := overlap (adjoint0 z0 z1) (adjoint1 z0 z1) w0 w1
def overlapProof : NativeEqualityCore.Proof := .ideal movedLabel movedArgument []
def certificate (compact : Bool) : NativeEqualityCore.Proof :=
  kernelProof compact overlapProof

theorem overlap_accepted :
    NativeEqualityCore.check [] [] overlapProof movedLabel movedArgument = true := by decide

theorem kernel_accepted (compact : Bool) :
    NativeEqualityCore.check [] [] (certificate compact)
      (kernel compact movedLabel) (kernel compact movedArgument) = true := by
  cases compact <;> decide

theorem missing_adjoint_rejected :
    NativeEqualityCore.check [] [] (.ideal movedLabel
      (overlap (mul0 z0 z1) (mul1 z0 z1) w0 w1) []) movedLabel
      (overlap (mul0 z0 z1) (mul1 z0 z1) w0 w1) = false := by decide

end Concise.NativeAdjointKernelCore
