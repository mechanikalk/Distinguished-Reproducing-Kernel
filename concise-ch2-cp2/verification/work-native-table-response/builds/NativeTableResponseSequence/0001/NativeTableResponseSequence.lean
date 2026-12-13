import NativeTableResponseWalk

/-! The two motions advance together from the mark. The first coordinate alternates order. The second follows the identity pair and records the common stopping point. -/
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

def Run (Q : X → X → Prop) (e : X) (U V : X → X → Prop) (z t : X) :=
  ∀ P : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
    (∀ D E, P D E e e) →
    (∀ D E a b c d, P E D a b → Advance Q e D E a c → Advance Q e Eq Eq b d → P D E c d) →
    P U V z t

def Synchronizes (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ U V x y k, Dilation Q U → Dilation Q V → U e x → V e k →
    Radial Q e y → SameProbes Q e y k e →
    ∀ z, K x y z ↔ ∃ t, K e e t ∧ Run Q e U V z t

def Sample (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  (∃ t, K e e t) ∧ ∀ t, K e e t → Response Q e f e e e f t

def Timed (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  LocalSpine Q e f o ∧ PreservesProbes Q K ∧ Synchronizes Q e K ∧ Sample Q e f K

theorem start (Q : X → X → Prop) (e : X) (U V : X → X → Prop) : Run Q e U V e e :=
  fun _ h _ => h U V

theorem Run.next (r : Run Q e V U x y) (u : Advance Q e U V x z)
    (s : Advance Q e Eq Eq y t) : Run Q e U V z t :=
  fun P init step => step U V x y z t (r P init step) u s

#print axioms Run
#print axioms Synchronizes
#print axioms Sample
#print axioms Timed
#print axioms start
#print axioms Run.next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
