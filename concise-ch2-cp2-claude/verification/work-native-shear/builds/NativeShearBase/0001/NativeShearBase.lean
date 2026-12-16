import NativePolarReturnDual

/-! Generate a comparison by moving the two slots independently from one reference value. No determinant formula is specified. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def AlongColumn (Q : X → X → Prop) (e x y u : X) :=
  ∃ a w, ProjectiveScale Q e a y w ∧ IntrinsicSum Q x w u

structure StablePair (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) : Prop where
  seed : A e f e
  first : ∀ {x y z a u t}, A x y z → ProjectiveScale Q e a x u →
    ProjectiveScale Q e a z t → A u y t
  second : ∀ {x y z a v t}, A x y z → ProjectiveScale Q e a y v →
    ProjectiveScale Q e a z t → A x v t
  left : ∀ {x y z u}, A x y z → AlongColumn Q e x y u → A u y z
  right : ∀ {x y z v}, A x y z → AlongColumn Q e y x v → A x v z

def GeneratedPair (Q : X → X → Prop) (e f x y z : X) :=
  ∀ A, StablePair Q e f A → A x y z

theorem generated_stable (Q : X → X → Prop) (e f : X) :
    StablePair Q e f (GeneratedPair Q e f) :=
  ⟨fun _ d => d.seed,fun a b c _ d => d.first (a _ d) b c,
    fun a b c _ d => d.second (a _ d) b c,fun a b _ d => d.left (a _ d) b,
    fun a b _ d => d.right (a _ d) b⟩

#print axioms AlongColumn
#print axioms StablePair
#print axioms GeneratedPair
#print axioms generated_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
