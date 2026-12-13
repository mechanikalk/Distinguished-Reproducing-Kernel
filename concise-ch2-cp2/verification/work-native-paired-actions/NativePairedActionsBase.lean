import NativeTableResponseDual

/-! Two simultaneous changes of index, one on rows and one on columns. Both preserve pencil comparisons and fix the origin. All entries retain their labels. -/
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure Action (K : X → X → X → Prop) (o : X) (M N : X → X → Prop) : Prop where
  rows : Generation.Parallel (KernelEdges K) M
  cols : Generation.Parallel (KernelEdges K) N
  left : M o o
  right : N o o
  labels : ∀ {x y u v}, M x u → N y v → ∀ z, K x y z ↔ K u v z

def Reach (K : X → X → X → Prop) (e o : X) :=
  ∀ a, Radial (KernelEdges K) e a → ¬ Origin (KernelEdges K) a →
    ∃ M N, Action K o M N ∧ M e a ∧ ∀ b, M e b → a=b

theorem Action.edge (d : Action K o M N) (mx : M x u) (ny : N y v) :
    KernelEdges K x y ↔ KernelEdges K u v :=
  exists_congr fun _ => exists_congr fun _ => and_congr (d.labels mx ny _) Iff.rfl

theorem Action.origin (d : Action K o M N) (mx : M x u) :
    Origin (KernelEdges K) x ↔ Origin (KernelEdges K) u := by
  constructor
  · intro h y hit
    obtain ⟨_,t⟩ := d.cols.onto y
    exact h _ ((d.edge mx t).mpr hit)
  · intro h y hit
    obtain ⟨_,t⟩ := d.cols.total y
    exact h _ ((d.edge mx t).mp hit)

#print axioms Action
#print axioms Reach
#print axioms Action.edge
#print axioms Action.origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
