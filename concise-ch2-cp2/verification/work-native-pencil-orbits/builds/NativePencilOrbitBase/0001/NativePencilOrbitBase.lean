import NativeAreaDual

/-! Work with one pencil of comparisons. The exchange motion need only fix
the diagonal, and the slides need only reach the silent class of the first mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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

def CenterSlides (Q : X → X → Prop) (e f o : X) :=
  ∀ x, ∃ M y, Slide Q f M ∧ M x y ∧ Same Q e o y

def ExchangeAxes (Q : X → X → Prop) (e f : X) :=
  ∃ S, Bridge Q Q S ∧ S e f ∧ S f e ∧
    ∀ {k x}, Corner Q e f k → Radial Q k x → S x x

structure Spine (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  pin : ∀ {x}, Origin Q x → x=o
  unit : ¬ Origin Q e
  low : ∀ x, Radial Q e x ↔ Same Q f o x
  pencil : ∀ {a}, Radial Q e a → ¬ Origin Q a → ∀ x, Radial Q a x ↔ Radial Q e x
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  exchange : ExchangeAxes Q e f
  orbits : Homogeneous Q e
  center : CenterSlides Q e f o
  scale : ParallelOrbit Q e

def Aligned (Q : X → X → Prop) (x y : X) :=
  ∃ z, Radial Q x z ∧ SameRow Q z y

#print axioms CenterSlides
#print axioms ExchangeAxes
#print axioms Spine
#print axioms Aligned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
