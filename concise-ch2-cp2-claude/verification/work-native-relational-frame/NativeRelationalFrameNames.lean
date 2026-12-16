import NativeRelationalFrameDetection
import NativeRelationalFrameSaturation

/-! Observable values come from the images of one point. Recognition only compares the incidence of two candidate names against those images. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

def Seen (K : X → X → X → Prop) (e o t : X) :=
  ∃ M N, Action K o M N ∧ M e t

def Recognizes (K : X → X → X → Prop) (e o : X) :=
  ∀ a b, Radial (KernelEdges K) e a → Radial (KernelEdges K) e b →
    (∀ t, Seen K e o t → (KernelEdges K a t ↔ KernelEdges K b t)) → a=b

def Section (K : X → X → X → Prop) (e : X) :=
  ∀ x, ∃ z, K x e z

def Identifies (K : X → X → X → Prop) (e o : X) :=
  ConstantRow K o e ∧ (∀ x z, ConstantRow K x z → x=o ∧ z=e) ∧
    (∀ y, ¬ K o y o)

def ReciprocalHits (K : X → X → X → Prop) (e o : X) :=
  (∃ x, K x e o) ∧ ∀ x y, K x y o → K y x o

def Generates (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Identifies K e o ∧ ReciprocalHits K e o ∧ Section K e ∧ Recognizes K e o ∧
    Detects Q e f ∧ ExchangeAxes Q e f ∧ Homogeneous Q e ∧ Agree K (Walk K e f o)

theorem sees (h : Seen K e o t) : Move K e o t e t := by
  obtain ⟨_,_,m,v⟩ := h
  exact ⟨_,_,m,v,v⟩

theorem reads_unit (h : Test K e o x e a) (v : Seen K e o t) :
    KernelEdges K x t ↔ KernelEdges K a t :=
  h.2 t t (sees v)

theorem reads_self (r : Recognizes K e o) (rx : Radial (KernelEdges K) e x)
    (h : Test K e o x e a) : x=a :=
  r _ _ rx h.1 fun _ => reads_unit h

theorem recognized (d : Frame K e f o) : Recognizes K e o := by
  intro a b ra rb v
  apply d.spine.axis_unique ra rb
  intro t rt
  rcases (d.orbit t).mp rt with ht|m
  · exact ⟨fun k => (ht _ (d.turn k)).elim,fun k => (ht _ (d.turn k)).elim⟩
  · exact v _ m

theorem Identifies.edges (d : Identifies K e o) (x y : X) :
    KernelEdges K x y ↔ K x y o :=
  ⟨fun ⟨_,_,k,h⟩ => (d.2.1 _ _ h).1 ▸ k,fun k => ⟨_,_,k,d.1⟩⟩

theorem Identifies.origin (d : Identifies K e o) : Origin (KernelEdges K) o :=
  fun y h => d.2.2 y ((d.edges _ _).mp h)

theorem Identifies.symm (d : Identifies K e o) (r : ReciprocalHits K e o) (x y : X) :
    KernelEdges K x y → KernelEdges K y x :=
  fun h => (d.edges _ _).mpr (r.2 x y ((d.edges _ _).mp h))

#print axioms Seen
#print axioms Recognizes
#print axioms Section
#print axioms Identifies
#print axioms ReciprocalHits
#print axioms Generates
#print axioms sees
#print axioms reads_unit
#print axioms reads_self
#print axioms recognized
#print axioms Identifies.edges
#print axioms Identifies.origin
#print axioms Identifies.symm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
