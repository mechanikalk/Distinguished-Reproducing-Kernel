import NativeTriangleDual

/-! Only elementary column additions. Observations on a collapsed pair have one common value. The scalar slots are read by two independent grid columns. -/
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

variable {M N D : X → X → Prop}

structure ShearTest (Q : X → X → Prop) (e : X) (S : X → X → Prop) : Prop where
  left : ∀ {x y u}, AlongColumn Q e x y u → S x y → S u y
  right : ∀ {x y v}, AlongColumn Q e y x v → S x y → S x v
  flat : ∀ {x y}, S x x → S y y

def ShearPath (Q : X → X → Prop) (e x y u v : X) :=
  ∀ S, ShearTest Q e S → S x y → S u v

def PanelMove (Q : X → X → Prop) (e f o a b c d : X) :=
  ∃ x y u v, Grid Q e f a o x ∧ Grid Q e f o b y ∧ Grid Q e f c o u ∧ Grid Q e f o d v ∧
    ShearPath Q e x y u v

#print axioms ShearTest
#print axioms ShearPath
#print axioms PanelMove
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
