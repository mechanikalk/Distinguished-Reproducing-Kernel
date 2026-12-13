import NativeWholeExistence
import NativeWholeClassification

/-! Reading arithmetic from a reproduced state, and the precise scope of uniqueness when marks can change. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem feedback_exists :
    (∃ K, Reproduces K e f o ∧ Equivalent Q (KernelEdges K)) ↔ DualTests Q e f o :=
  (exists_congr fun _ => and_congr reproduces_iff Iff.rfl).trans tests_exist.symm

theorem Reproduces.drawing (g : Reproduces K e f o) (eq : Equivalent Q (KernelEdges K)) :
    CompleteState Q e f o K :=
  complete_iff.mpr ⟨reproduces_iff.mp g,eq⟩

theorem Reproduces.decode (g : Reproduces K e f o) :
    let Q := KernelEdges K
    ShearArithmetic Q e f ∧
    ∀ L, ProjectionTable Q e f o L →
      ShearDecoder L Q e f o ∧ Agree (TableReturn L) L ∧
      Agree (GraphKernel L true) K ∧
      Agree (GraphKernel L false) (ReverseValue Q e (Renew Q e f o)) := by
  refine ⟨(measured_iff.mpr g.tests).arithmetic,?_⟩
  intro L v
  obtain ⟨a,b,c,d⟩ := projection_decoder g.tests v
  exact ⟨a,b,fun x y z => (c x y z).trans (g.repeated.reapply x y z).symm,d⟩

theorem Reproduces.original (g : Reproduces K e f o) :
    Agree K (Regenerate K e f o) ∧ Agree K (Echo K e f o) ∧
    (∀ x y, AxisValue (KernelEdges K) e (K x y)) ∧
    (∀ D, Transport K D ↔ ProbeSymmetry (KernelEdges K) D) := by
  have d := reproduces_iff.mp g
  obtain ⟨p,a,c,v⟩ := datum_iff.mp d
  refine ⟨(decisive_iff.mpr d).2.2,(echo_iff.mpr d).2.2,?_,(datum_input d).symmetries⟩
  intro x y
  obtain ⟨_,r,k,one⟩ := dual_value p a c true x y
  exact ⟨_,r,(v x y _).mpr k,fun z m => one _ ((v x y z).mp m)⟩

theorem feedback_unique (g : Reproduces K e f o) (r : Reproduces L e i j)
    (eq : Equivalent (KernelEdges K) (KernelEdges L)) : o=j ∧ Agree K L :=
  echo_same (echo_iff.mpr (reproduces_iff.mp g)) (echo_iff.mpr (reproduces_iff.mp r)) eq

theorem feedback_marks (g : Reproduces K e f o) (r : Reproduces K a b v) :
    o=v ∧ e=a := complete_marks (complete_test_iff.mpr (reproduces_iff.mp g))
      (complete_test_iff.mpr (reproduces_iff.mp r))

def UnmarkedReturn (Q : X → X → Prop) (K : X → X → X → Prop) :=
  ∃ e f o, Reproduces K e f o ∧ Equivalent Q (KernelEdges K)

theorem unmarked_solution : UnmarkedReturn Q K ↔ Solution Q K :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr reproduces_iff Iff.rfl

theorem feedback_correspondence (g : Reproduces K e f o) (r : Reproduces L a b v) :
    (∃ D, Bridge (KernelEdges K) (KernelEdges L) D) ↔
    ∃ M, CoherentMove M (KernelEdges K) (KernelEdges L) e a K L :=
  equivalent_states ⟨reproduces_iff.mp g,fun _ _ => Iff.rfl⟩
    ⟨reproduces_iff.mp r,fun _ _ => Iff.rfl⟩

theorem unmarked_alternatives (h : UnmarkedReturn Q K) :
    (∀ L, UnmarkedReturn Q L → ∃ D, Corresponds D K L) ∧
    ∃ A B D, UnmarkedReturn Q A ∧ UnmarkedReturn Q B ∧ ¬ Agree A B ∧ Corresponds D A B := by
  have s := unmarked_solution.mp h
  obtain ⟨_,_,_,a,b,v⟩ := two_representatives (solution_iff.mpr ⟨_,s⟩)
  exact ⟨fun _ l => same_incidence s (unmarked_solution.mp l),
    _,_,_,unmarked_solution.mpr a,unmarked_solution.mpr b,v⟩

#print axioms feedback_exists
#print axioms Reproduces.drawing
#print axioms Reproduces.decode
#print axioms Reproduces.original
#print axioms feedback_unique
#print axioms feedback_marks
#print axioms UnmarkedReturn
#print axioms unmarked_solution
#print axioms feedback_correspondence
#print axioms unmarked_alternatives
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
