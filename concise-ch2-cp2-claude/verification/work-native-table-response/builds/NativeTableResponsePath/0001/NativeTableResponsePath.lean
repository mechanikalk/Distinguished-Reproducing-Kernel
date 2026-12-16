import NativeTableResponseSequence

/-! At every step either order is permitted. The comparison on the marked diagonal selects the stopping value. -/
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

def Path (Q : X → X → Prop) (e : X) (U V : X → X → Prop) (z t : X) :=
  ∀ P : X → X → Prop, P e e →
    (∀ a b c d, P a b → (Advance Q e U V a c ∨ Advance Q e V U a c) →
      Advance Q e Eq Eq b d → P c d) → P z t

def Responds (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ U V x y k, Dilation Q U → Dilation Q V → U e x → V e k →
    Radial Q e y → SameProbes Q e y k e →
    ∀ z, K x y z ↔ ∃ t, K e e t ∧ Path Q e U V z t

def FreeData (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  LocalSpine Q e f o ∧ PreservesProbes Q K ∧ Responds Q e K ∧ Sample Q e f K

theorem Run.path (r : Run Q e U V z t) : Path Q e U V z t := by
  refine r (fun D E x y => Path Q e D E x y) (fun _ _ P h _ => h) ?_
  intro D E a b c d prev adv tick P h step
  exact step a b c d (prev P h (fun _ _ _ _ g i => step _ _ _ _ g i.symm)) (.inl adv) tick

#print axioms Path
#print axioms Responds
#print axioms FreeData
#print axioms Run.path
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
