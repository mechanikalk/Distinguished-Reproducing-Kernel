import NativeShearDual

/-! Compare the two ways to test a table cell against an arbitrary incidence probe. -/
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

def PossibleHit (Q : X → X → Prop) (K : X → X → X → Prop) (x y t : X) :=
  ∃ z, K x y z ∧ Q z t

def RequiredHit (Q : X → X → Prop) (K : X → X → X → Prop) (x y t : X) :=
  ∀ z, K x y z → Q z t

def CellTest (Q : X → X → Prop) (K : X → X → X → Prop) :=
  ∀ x y t, PossibleHit Q K x y t → RequiredHit Q K x y t

def CellLaws (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  MotionCore Q e f o ∧ (∃ M, Slide Q f M ∧ M o e) ∧
  Subtable (Recorded Q e f) K ∧ (∀ x y, KernelEdges K x y → Q x y) ∧ CellTest Q K

def TableLaws (K : X → X → X → Prop) (e f o : X) :=
  CellLaws (KernelEdges K) e f o K

def HasCells (Q : X → X → Prop) := ∃ e f o K, CellLaws Q e f o K

theorem cell_test_iff : CellTest Q K ↔ ∀ x y z w, K x y z → K x y w → SameRow Q z w :=
  ⟨fun h x y z w a b t =>
    ⟨fun g => h x y t ⟨z,a,g⟩ w b,fun g => h x y t ⟨w,b,g⟩ z a⟩,
   fun h x y t ⟨z,a,g⟩ w b => (h x y z w a b t).mp g⟩

theorem inclusion_spine (m : MotionCore Q e f o) (s : ∃ M, Slide Q f M ∧ M o e)
    (i : Subtable (Recorded Q e f) K) (j : ∀ x y, KernelEdges K x y → Q x y) :
    Spine Q e f o := by
  refine MotionSketch.spine ⟨m,s,?_⟩
  intro he
  apply Replays.active (e:=e) (f:=f) (o:=o) (Q:=Q) _ he
  refine ⟨m,s,?_⟩
  intro a z _ g v
  have hit := j a e ⟨o,z,i _ _ _ g,fun y => i _ _ _ (v y)⟩
  exact (he a (m.symm a e hit)).elim

theorem radial_row_pin (p : Spine Q e f o) (rx : Radial Q e x) (r : SameRow Q x y) : x=y := by
  have low := (p.low x).mp rx
  have ry := (p.low y).mpr (fun w t => (low w t).trans (r w))
  exact p.axis_unique rx ry (fun w _ => r w)

#print axioms PossibleHit
#print axioms RequiredHit
#print axioms CellTest
#print axioms CellLaws
#print axioms TableLaws
#print axioms HasCells
#print axioms cell_test_iff
#print axioms inclusion_spine
#print axioms radial_row_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
