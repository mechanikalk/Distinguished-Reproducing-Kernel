import NativeProjectiveBalanceSteps
import NativeProjectiveBalanceRaw
import NativeProjectiveBalanceRight

/-! Local invariance, growth on one column, and a comparison between right triangles. No degree, terminal label or number of steps is given. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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

def FixedAlong (Q : X → X → Prop) (y x u : X) :=
  Origin Q y ∨ Same Q y x u

def Local (K : X → X → X → Prop) :=
  (∀ x y u, FixedAlong (KernelEdges K) y x u → ∀ z, K x y z ↔ K u y z) ∧
  (∀ x y v, FixedAlong (KernelEdges K) x y v → ∀ z, K x y z ↔ K x v z)

def Reached (K : X → X → X → Prop) (e f o a z t : X) :=
  ∃ i j, Track K e f o a i j ∧ Step K e f o a i z ∧ Step K e f o e j t

def Column (K : X → X → X → Prop) (e f o : X) :=
  ∀ a, Radial (KernelEdges K) e a → ∀ z, K a e z →
    ∃ t, K e e t ∧ Reached K e f o a z t

def EqualLegs (K : X → X → X → Prop) (e f o x y : X) :=
  FixedAlong (KernelEdges K) x o y ∧
    ∀ s, Leg K e f o o x s ↔ Leg K e f o o y s

def Transfer (K : X → X → X → Prop) (e f o x y z w : X) :=
  ∃ s t r, Leg K e f o o x s ∧ Leg K e f o x y t ∧
    Apply K e o z s r ∧ Apply K e o r t w

def Conserves (K : X → X → X → Prop) (e f o : X) :=
  ∃ w, ∀ x y, EqualLegs K e f o x y → ∀ z, K x x z → Transfer K e f o x y z w

def Partial (K : X → X → X → Prop) (e f o : X) :=
  Frame K e f o ∧ Local K ∧ Column K e f o

def Balanced (K : X → X → X → Prop) (e f o : X) :=
  Partial K e f o ∧ Conserves K e f o

def Meets (K : X → X → X → Prop) (e : X) :=
  ∀ a, Radial (KernelEdges K) e a → ∃ z, K a e z

#print axioms FixedAlong
#print axioms Local
#print axioms Reached
#print axioms Column
#print axioms EqualLegs
#print axioms Transfer
#print axioms Conserves
#print axioms Partial
#print axioms Balanced
#print axioms Meets
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
