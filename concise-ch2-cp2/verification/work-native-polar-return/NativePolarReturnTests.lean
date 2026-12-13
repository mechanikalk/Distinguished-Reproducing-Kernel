import NativePolarReturnAxis
import NativePolarReturnGreatest

/-! Two tests in the language of incidence. Neither test calls the arithmetic or the metric. -/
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

def SlideTest (Q : X → X → Prop) (e f o : X) :=
  MotionCore Q e f o ∧ ReturnsTo Q e f o

def CornerTest (Q : X → X → Prop) (e f o : X) :=
  MotionCore Q e f o ∧ (∃ x y, Q x y) ∧
  (∃ M, Slide Q f M ∧ M o e) ∧ ∃ D, ReturnsCorner Q e f o D

def Reproducing (Q : X → X → Prop) := ∃ e f o, SlideTest Q e f o

theorem SlideTest.sketch (h : SlideTest Q e f o) : MotionSketch Q e f o := by
  obtain ⟨_,_,_,_,_,_,_,m,_,_,_,_,v,j,_⟩ :=
    h.2 Eq Eq (unchanged Q) (unchanged Q) rfl rfl
  exact ⟨h.1,⟨_,m,j⟩,h.1.active ⟨_,_,v⟩⟩

theorem CornerTest.sketch (h : CornerTest Q e f o) : MotionSketch Q e f o :=
  ⟨h.1,h.2.2.1,h.1.active h.2.1⟩

theorem slide_test_iff : SlideTest Q e f o ↔ Start Q e f o := by
  refine ⟨fun h => h.2.start h.sketch.spine,fun s => ?_⟩
  exact ⟨(motion_converse s.1.spine).toMotionCore,(slide_return_iff s.1.spine).mpr s⟩

theorem corner_test_iff : CornerTest Q e f o ↔ Start Q e f o := by
  constructor
  · intro h
    obtain ⟨_,d⟩ := h.2.2.2
    exact d.start h.sketch.spine
  intro s
  have m := motion_converse s.1.spine
  obtain ⟨_,_,_,_,g⟩ := s.2.2
  exact ⟨m.toMotionCore,⟨_,_,g⟩,m.slide,_,twin_return s⟩

theorem reproducing_iff : Reproducing Q ↔ Joint Q :=
  (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => slide_test_iff).trans
    (joint_iff.trans has_start).symm

theorem reproducing_corner : Reproducing Q ↔ ∃ e f o, CornerTest Q e f o :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    slide_test_iff.trans corner_test_iff.symm

#print axioms SlideTest
#print axioms CornerTest
#print axioms Reproducing
#print axioms SlideTest.sketch
#print axioms CornerTest.sketch
#print axioms slide_test_iff
#print axioms corner_test_iff
#print axioms reproducing_iff
#print axioms reproducing_corner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
