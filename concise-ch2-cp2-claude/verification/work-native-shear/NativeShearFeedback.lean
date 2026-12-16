import NativeShearBase

/-! Compare how rows respond to the same probes. A scale must track the change at every matching pair. Test only the origin row and the unit column of the result. -/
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

def Deflect (Q : X → X → Prop) (e x y w u : X) :=
  ∃ a v, SameProbes Q w y a e ∧ ProjectiveScale Q e a x v ∧ IntrinsicSum Q w v u

def Follow (Q : X → X → Prop) (e x y h : X) :=
  ∀ u v, SameProbes Q x y u v →
    ∃ z, Deflect Q e u v u z ∧ ProjectiveScale Q e h u z

def Relay (Q : X → X → Prop) (e x y w z : X) :=
  ∃ u h, Deflect Q e x y w u ∧ Follow Q e x y h ∧ ProjectiveScale Q e h u z

def Recorded (Q : X → X → Prop) (e f x y z : X) :=
  ∃ u v, Relay Q e x y e u ∧ Relay Q e x y f v ∧ GeneratedPair Q e f u v z

def FeedsBack (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) :=
  ∀ a z, Radial Q e a → K a e o → ConstantRow K o z → Q a z

def Replays (Q : X → X → Prop) (e f o : X) :=
  MotionCore Q e f o ∧ (∃ M, Slide Q f M ∧ M o e) ∧
    FeedsBack Q e o (Recorded Q e f)

#print axioms Deflect
#print axioms Follow
#print axioms Relay
#print axioms Recorded
#print axioms FeedsBack
#print axioms Replays
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
