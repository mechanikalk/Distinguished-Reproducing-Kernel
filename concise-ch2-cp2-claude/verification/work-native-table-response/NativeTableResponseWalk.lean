import NativeTableResponseBase

/-! Test the labels on one line by advancing through two dilations in alternating order. An advance adds the successive image to its input. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Advance (Q : X → X → Prop) (e : X) (U V : X → X → Prop) (r s : X) :=
  Radial Q e s ∧ ∃ a b, V r a ∧ U a b ∧ IntrinsicSum Q r b s

def Return (Q : X → X → Prop) (e : X) (U V : X → X → Prop) (z : X) :=
  ∃ r t, Advance Q e U V e r ∧ Advance Q e V U r t ∧ Advance Q e U V t z

def LineRule (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ U V x y k, Dilation Q U → Dilation Q V → U e x → V e k →
    Radial Q e y → SameProbes Q e y k e → ∀ z, K x y z ↔ Return Q e U V z

def PencilData (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  LocalSpine Q e f o ∧ PreservesProbes Q K ∧ LineRule Q e K

def AxialArea (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  ∀ x y, Radial Q e x → Radial Q e y →
    (∃ z, K x y z) ∧ ∀ z, K x y z → Response Q e f x y e f z

#print axioms Advance
#print axioms Return
#print axioms LineRule
#print axioms PencilData
#print axioms AxialArea
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
