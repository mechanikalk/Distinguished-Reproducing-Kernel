import NativeContinuityDual

/-! Affine projective charts on the original point carrier. A chart
is defined away from its exceptional hyperplane. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

def ChartAt (Q : X → X → Prop) (e f x y z : X) :=
  ∃ a, NativeIncidenceDiagram.Shift Q e f x y a ∧ ¬ Origin Q a ∧ Scale Q e f a z x

def Regular (Q : X → X → Prop) (e f x y : X) :=
  ∃ a, NativeIncidenceDiagram.Shift Q e f x y a ∧ ¬ Origin Q a

#print axioms Regular
#print axioms ChartAt
#print axioms Area
#print axioms Stretch
#print axioms Volume
#print axioms SignedVolume
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
