import Concise.NativeAdjointKernelCore
import Concise.NativeFiniteSumCore

/-! The full variable-length kernel expansion uses bound label coordinates
and a bound coefficient. Matrix and evaluation point remain ambient. -/
namespace Concise.NativeExpansionCore
open NativeGeometryCore NativeEqualityCore NativeAdjointKernelCore

def coefficient : Term := .var 8
def left (compact : Bool) : Term := .mul coefficient (kernel compact movedLabel)
def right (compact : Bool) : Term := .mul coefficient (kernel compact movedArgument)

def problem (compact : Bool) : NativeFiniteSumCore.Problem :=
  ⟨[0, 1, 2, 3, 4, 5], [6, 7, 8], [], [], left compact, right compact⟩

def certificate (compact : Bool) : NativeEqualityCore.Proof :=
  .mul (.refl coefficient) (NativeAdjointKernelCore.certificate compact)

theorem accepted (compact : Bool) :
    NativeFiniteSumCore.check (certificate compact) (problem compact) = true := by
  cases compact <;> decide

end Concise.NativeExpansionCore
