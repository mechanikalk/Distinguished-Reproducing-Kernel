import UnitCore

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}


/-- Comparing a motion and its conjugate at the initial mark
    suffices for the square to commute on every row. -/
theorem un_turn (w : un_marked Q e o f M D P) (p : sc_pair Q A B)
    (et : A e t) (eu : D e u) (tv : D t v) (uv : A u v)
    (xy : A x y) (xa : D x a) (yb : D y b) (ac : A a c) : SameRow Q b c := by
  have d := w.2.2.2.2.1
  obtain ⟨s,sc⟩ := d.right c
  have q := ir_pair d.flip p
  have first : ir_push (fun a b => D b a) A e t := ⟨u,v,eu,tv,uv⟩
  have second : ir_push (fun a b => D b a) A x s := ⟨a,c,xa,sc,ac⟩
  exact (ir_push_row d yb sc).mp ((un_faithful w p q et first am_refl).1
    x x y s xy second am_refl)

/-- The same turn, with every name of each image row admitted. -/
def un_turn_sat (Q D : X → X → Prop) (x y : X) :=
  ∃ z, D x z ∧ SameRow Q z y

/-- Symmetry makes equality of contact rows also equality of columns. -/
theorem un_turn_bridge (d : Bridge Q Q D) (sym : ∀ x y, Q x y → Q y x) :
    Bridge Q Q (un_turn_sat Q D) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := d.left x
    exact ⟨y,y,xy,am_refl⟩
  · intro y
    obtain ⟨x,xy⟩ := d.right y
    exact ⟨x,y,xy,am_refl⟩
  rintro x y a b ⟨u,xu,ua⟩ ⟨v,yv,vb⟩
  exact (d.edge xu yv).trans ((ua v).trans (rw_column sym vb))

theorem un_turn_points (w : un_marked Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (eu : D e u) (iv : D i v) (uv : H u v) (fj : H f j) :
    un_turn_sat Q D j i ∧ sx_quiet Q i j := by
  obtain ⟨b,jb⟩ := w.2.2.2.2.1.left j
  refine ⟨⟨b,jb,un_turn w p ei eu iv uv fj w.2.2.2.2.2.1 jb ei⟩,?_⟩
  have quiet := oc_quiet w.1 p fj w.2.2.2.1
  intro t rt jt
  have te := (p.1.2.2 ei t).mpr (total_aligned_flip (rw_align rt))
  obtain ⟨a,ra,row⟩ := total_aligned_flip te
  exact quiet a ra ((rw_column w.1 row).mpr jt)

#print axioms un_turn
#print axioms un_turn_sat
#print axioms un_turn_bridge
#print axioms un_turn_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
