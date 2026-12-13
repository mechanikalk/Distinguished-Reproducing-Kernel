import NativeHomogeneousBase

/-! A frame test allows a panel move in any two of the three slots. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


structure FrameTest (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) : Prop where
  front : ∀ {a b c d t}, PanelMove Q e f o a b c d → A a b t → A c d t
  back : ∀ {a b c d t}, PanelMove Q e f o a b c d → A t a b → A t c d
  outer : ∀ {a b c d t}, PanelMove Q e f o a b c d → A a t b → A c t d

def FramePath (Q : X → X → Prop) (e f o a b c x y z : X) :=
  ∀ A, FrameTest Q e f o A → A a b c → A x y z

def FrameRead (Q : X → X → Prop) (e f o h z : X) :=
  Radial Q e z ∧ FramePath Q e f o h h h z e e

#print axioms FrameTest
#print axioms FramePath
#print axioms FrameRead
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
