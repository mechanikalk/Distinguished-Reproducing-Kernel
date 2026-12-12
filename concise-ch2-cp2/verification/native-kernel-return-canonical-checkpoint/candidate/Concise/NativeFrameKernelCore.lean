import Concise.NativeEqualityProblemCore
import Concise.NativeKernelReturnCore
import Concise.NativeCompanionCore

/-! The actual carried companion determines the tangent return. Its whole
kernel preservation follows from the unit direction and unit phase equations,
without supplying a separate unitary-matrix proposition to the checker. -/
set_option maxRecDepth 20000
namespace Concise.NativeFrameKernelCore
open NativeGeometryCore NativeCompanionCore

def pair00 : Term := sub (.mul a (.conj first)) (.mul first (.conj a))
def pair01 : Term := sub (.mul a (.conj second)) (.mul first (.conj b))
def pair10 : Term := sub (.mul b (.conj first)) (.mul second (.conj a))
def pair11 : Term := sub (.mul b (.conj second)) (.mul second (.conj b))
def trace : Term := .add pair00 pair11
def u00 : Term := .add pair00 trace
def u01 : Term := pair01
def u10 : Term := pair10
def u11 : Term := .add pair11 trace

def z0 : Term := .var 3
def z1 : Term := .var 4
def w0 : Term := .var 5
def w1 : Term := .var 6
def mul0 (x y : Term) : Term := .add (.mul u00 x) (.mul u01 y)
def mul1 (x y : Term) : Term := .add (.mul u10 x) (.mul u11 y)
def phaseNorm : Term := .mul (.conj delta) delta
def premises : List NativeIdealCore.Equation := [(NativeCompanionCore.norm, .one), (phaseNorm, .one)]
def original : Term := NativeKernelReturnCore.overlap z0 z1 w0 w1
def returned : Term := NativeKernelReturnCore.overlap
  (mul0 z0 z1) (mul1 z0 z1) (mul0 w0 w1) (mul1 w0 w1)
def multipliers : List Term :=
  [.mul (.mul original phaseNorm) (.add NativeCompanionCore.norm .one), original]
def overlapProof : NativeEqualityCore.Proof := .ideal returned original multipliers
def certificate (compact : Bool) : NativeEqualityCore.Proof :=
  NativeEqualityCore.kernelProof compact overlapProof

def problem (compact : Bool) : NativeEqualityProblemCore.Problem where
  parameters := [0, 1, 2, 3, 4, 5, 6]
  guards := []
  premises := premises
  left := NativeEqualityCore.kernel compact returned
  right := NativeEqualityCore.kernel compact original

theorem overlap_accepted :
    NativeEqualityCore.check [] premises overlapProof returned original = true := by decide

theorem accepted (compact : Bool) :
    NativeEqualityProblemCore.check (certificate compact) (problem compact) = true := by
  cases compact <;> decide

theorem missing_phase_premise_rejected :
    NativeEqualityCore.check [] [(NativeCompanionCore.norm, .one)]
      (.ideal returned original
        [.mul (.mul original phaseNorm) (.add NativeCompanionCore.norm .one)])
      returned original = false := by decide

end Concise.NativeFrameKernelCore
