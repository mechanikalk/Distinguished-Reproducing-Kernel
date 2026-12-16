import NativePolarTransportDual

/-! The candidate supplies labels rather than area or arithmetic operations.
Use one ordered reference pair per entry. -/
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

def Reference (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  (∀ x y, ∃ z, K x y z) ∧ ∀ x y z, K x y z → Response Q e f x y e f z

def Silent (Q : X → X → Prop) (x y : X) :=
  ∀ t, Radial Q y t → ¬ Q x t

def Flat (Q : X → X → Prop) (e f : X) :=
  ∀ x y, Silent Q x y → Response Q e f x y e f e

def Reproduces (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Site Q e f o K ∧ Reference Q e f K

#print axioms Reference
#print axioms Silent
#print axioms Flat
#print axioms Reproduces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
