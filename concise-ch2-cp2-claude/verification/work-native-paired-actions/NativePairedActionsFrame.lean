import NativePairedActionsBase

/-! Use the orbit at one mark, exchange and a single slide. The transverse silent class must distinguish any radial representative from other points with the same observations. -/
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

def Orbit (K : X → X → X → Prop) (e o : X) :=
  ∀ x, Radial (KernelEdges K) e x ↔
    Origin (KernelEdges K) x ∨ ∃ M N, Action K o M N ∧ M e x

def Swap (K : X → X → X → Prop) (o : X) :=
  ∀ M N, Action K o M N → Action K o N M

structure Frame (K : X → X → X → Prop) (e f o : X) : Prop where
  origin : Origin (KernelEdges K) o
  meeting : ∃ a, Radial (KernelEdges K) e a ∧ KernelEdges K a e
  reciprocity : ∀ x, KernelEdges K e x ↔ KernelEdges K x e
  transverse : Same (KernelEdges K) f o e
  distinguish : ∀ a x, Radial (KernelEdges K) e a →
    Same (KernelEdges K) f o x → Same (KernelEdges K) e a x → a=x
  observe : ∀ x, Same (KernelEdges K) e o x ∨
    ∃ b, Radial (KernelEdges K) e b ∧ KernelEdges K x b
  along : AlongTable (KernelEdges K) e f K
  slide : ∃ M, Slide (KernelEdges K) f M ∧ M o e
  orbit : Orbit K e o
  swap : Swap K o

def Compose (M N : X → X → Prop) (x z : X) := ∃ y, M x y ∧ N y z

theorem Action.reverse (h : Action K o M N) : Action K o (Reverse M) (Reverse N) :=
  ⟨⟨h.rows.onto,h.rows.total,fun n a b => (h.rows.compare n a b).symm⟩,
    ⟨h.cols.onto,h.cols.total,fun n a b => (h.cols.compare n a b).symm⟩,
    h.left,h.right,fun a b z => (h.labels a b z).symm⟩

theorem Action.compose (h : Action K o M N) (l : Action K o U V) :
    Action K o (Compose M U) (Compose N V) := by
  refine ⟨parallel_join h.rows l.reverse.rows,parallel_join h.cols l.reverse.cols,
    ⟨o,h.left,l.left⟩,⟨o,h.right,l.right⟩,?_⟩
  rintro _ _ _ _ ⟨_,a,c⟩ ⟨_,b,d⟩ z
  exact (h.labels a b z).trans (l.labels c d z)

#print axioms Orbit
#print axioms Swap
#print axioms Frame
#print axioms Compose
#print axioms Action.reverse
#print axioms Action.compose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
