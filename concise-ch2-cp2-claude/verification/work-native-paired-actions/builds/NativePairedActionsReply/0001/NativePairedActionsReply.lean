import NativePairedActionsTest

/-! Read every comparison with paired actions and a slide. There is no scalar, dilation, intrinsic summation, pairing, area or external time graph in these definitions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Aperture (K : X → X → X → Prop) (e f o x w : X) :=
  ∃ a, Apply K e o x w a ∧ ShiftBy (KernelEdges K) e f o w a e

def MeasureAt (K : X → X → X → Prop) (e f o x z : X) :=
  let P := ShiftBy (KernelEdges K) e f o
  let T := Apply K e o
  let W := Aperture K e f o
  (∃ w u v t j, (W x w ∧ W u v ∧ P x t u ∧ ¬ Origin (KernelEdges K) t ∧ P v j w) ∧
    ∃ a b c, T j w a ∧ T a z b ∧ T b w c ∧ T v t c) ∨
  ((¬ ∃ w, W x w) ∧ Origin (KernelEdges K) z)

def Reply (K : X → X → X → Prop) (e f o x y z : X) :=
  ∃ a, Test K e o x y a ∧ MeasureAt K e f o a z

def Occupied (K : X → X → X → Prop) (e o : X) :=
  ∀ a, Radial (KernelEdges K) e a → ∃ x y z, Test K e o x y a ∧ K x y z

def Input (K : X → X → X → Prop) (e f o : X) :=
  Marked K e f o ∧ ∀ x y z, K x y z → Reply K e f o x y z

def Rebuilds (K : X → X → X → Prop) (e f o : X) :=
  Marked K e f o ∧ Agree K (Reply K e f o)

#print axioms Aperture
#print axioms MeasureAt
#print axioms Reply
#print axioms Occupied
#print axioms Input
#print axioms Rebuilds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
