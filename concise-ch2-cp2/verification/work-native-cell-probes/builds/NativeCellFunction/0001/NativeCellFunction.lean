import NativeCellBase

/-! A table given by a function agrees with all its own generated labels exactly when its graph passes the cell tests and the required motion tests. -/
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
variable {e f g i j x y z w o a b c r s t u v : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def GraphOf (k : X → X → X) (x y z : X) := k x y = z

def FunctionTest (k : X → X → X) (e f o : X) :=
  let Q := KernelEdges (GraphOf k)
  MotionCore Q e f o ∧ (∃ M, Slide Q f M ∧ M o e) ∧
    ∀ x y z, Recorded Q e f x y z → k x y = z

variable {k l : X → X → X}

theorem function_test : FunctionTest k e f o ↔ TableLaws (GraphOf k) e f o := by
  constructor
  · rintro ⟨m,s,g⟩
    refine ⟨m,s,g,fun _ _ t => t,?_⟩
    rintro x y t ⟨z,hz,v⟩ w hw
    exact ((Eq.symm hz).trans hw) ▸ v
  exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem recorded_pointwise (p : Spine Q e f o)
    (g : ∀ x y z, Recorded Q e f x y z → k x y = z)
    (h : ∀ x y z, Recorded Q e f x y z → l x y = z) (x y : X) : k x y = l x y := by
  obtain ⟨z,v⟩ := recorded_total p x y
  exact (g x y z v).trans (h x y z v).symm

#print axioms GraphOf
#print axioms FunctionTest
#print axioms function_test
#print axioms recorded_pointwise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
