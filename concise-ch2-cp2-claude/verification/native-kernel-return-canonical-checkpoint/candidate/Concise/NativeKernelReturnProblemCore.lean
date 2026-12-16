import Concise.NativeEqualityProblemCore
import Concise.NativeKernelReturnCore

/-! The full kernel sentence includes all four matrix entries and all four
point coordinates as universal parameters, with the four column equalities
as premises. Both kernel signs use the same checked derivation mechanism. -/
namespace Concise.NativeKernelReturnProblemCore
open NativeKernelReturnCore

def problem (compact : Bool) : NativeEqualityProblemCore.Problem where
  parameters := [0, 1, 2, 3, 4, 5, 6, 7]
  guards := []
  premises := premises
  left := NativeEqualityCore.kernel compact returned
  right := NativeEqualityCore.kernel compact original

theorem accepted (compact : Bool) :
    NativeEqualityProblemCore.check (certificate compact) (problem compact) = true :=
  kernel_accepted compact

end Concise.NativeKernelReturnProblemCore
