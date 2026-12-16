import Concise.NativeEqualityCore

/-! A generic unitary two-coordinate change preserves the entire compact and
noncompact chart kernel. The inverse branch uses total congruence, so the
certificate has no excluded zero-denominator points. -/
namespace Concise.NativeKernelReturnCore
open NativeGeometryCore NativeIdealCore NativeEqualityCore

def overlap (a b c d : Term) : Term := .add (.mul a (.conj c)) (.mul b (.conj d))
def u00 : Term := .var 0
def u01 : Term := .var 1
def u10 : Term := .var 2
def u11 : Term := .var 3
def z0 : Term := .var 4
def z1 : Term := .var 5
def w0 : Term := .var 6
def w1 : Term := .var 7

def mul0 (a b : Term) : Term := .add (.mul u00 a) (.mul u01 b)
def mul1 (a b : Term) : Term := .add (.mul u10 a) (.mul u11 b)

def premises : List Equation :=
  [(overlap u00 u10 u00 u10, .one),
   (overlap u00 u10 u01 u11, .zero),
   (overlap u01 u11 u00 u10, .zero),
   (overlap u01 u11 u01 u11, .one)]

def original : Term := overlap z0 z1 w0 w1
def returned : Term := overlap (mul0 z0 z1) (mul1 z0 z1) (mul0 w0 w1) (mul1 w0 w1)
def multipliers : List Term :=
  [.mul z0 (.conj w0), .mul z0 (.conj w1), .mul z1 (.conj w0), .mul z1 (.conj w1)]

def overlapProof : NativeEqualityCore.Proof := .ideal returned original multipliers
def certificate (compact : Bool) : NativeEqualityCore.Proof := kernelProof compact overlapProof

theorem overlap_accepted :
    NativeEqualityCore.check [] premises overlapProof returned original = true := by decide

theorem kernel_accepted (compact : Bool) :
    NativeEqualityCore.check [] premises (certificate compact)
      (kernel compact returned) (kernel compact original) = true := by
  cases compact <;> decide

theorem missing_unitary_premises_rejected :
    NativeEqualityCore.check [] [] (.ideal returned original []) returned original = false := by decide

theorem incorrect_multiplier_rejected :
    NativeEqualityCore.check [] premises
      (.ideal returned original [.one, .one, .one, .one]) returned original = false := by decide

end Concise.NativeKernelReturnCore
