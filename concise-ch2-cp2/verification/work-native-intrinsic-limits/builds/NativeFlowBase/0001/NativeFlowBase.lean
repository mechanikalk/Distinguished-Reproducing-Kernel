import NativeSeedFeedback

/-! Rational coordinates and an explicit modulus for comparison tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


def mag : Int → Nat
  | .ofNat n => n
  | .negSucc n => n.succ

def size (z : GaussianCode) : Nat := mag z.re * mag z.re + mag z.im * mag z.im
def den (z : GaussianCode) : Nat := z.den.succ * z.den.succ
def normCode (z : GaussianCode) : GaussianCode := Root.realCode (size z) (den z)
def stepCode (z : GaussianCode) : GaussianCode := Root.realCode (den z + size z) (den z)
def starCode (z : GaussianCode) : GaussianCode := ⟨z.re,-z.im,z.den⟩

def Close (a b c d k : Nat) := a*d*k < b*d + c*b*k

def RapidCode (Q : X → X → Prop) (e f : X) (C : Nat → GaussianCode) :=
  ∀ n r s, n ≤ r → n ≤ s → PointNear Q e f (C r) (C s) n

def Modulus (A D : Nat → Nat) (F : Nat → Nat) :=
  ∀ k r s, F k ≤ r → F k ≤ s → Close (A r) (D r) (A s) (D s) k

#print axioms starCode
#print axioms RapidCode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
