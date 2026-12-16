import ReturnMidCentral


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

variable {L : X → X → X → Prop}

variable {R S T U V : X → X → Prop}


theorem mi_same_move (s : Equivalent Q R) (h : mi_same Q M N) : mi_same R M N := by
  obtain ⟨D,d⟩ := h
  have rel (M : X → X → Prop) (x y : X) : ProbeHit Q M x y ↔ ProbeHit R M x y :=
    exists_congr fun _ => and_congr Iff.rfl (s _ _)
  exact ⟨D,d.left,d.right,fun a b => (rel M _ _).symm.trans
    ((d.edge a b).trans (rel N _ _))⟩

theorem mi_two_move (s : Equivalent Q R) (h : mi_two Q) : mi_two R := by
  intro A B C a b c
  exact (h A B C (ro_pair_move s.reverse a) (ro_pair_move s.reverse b)
    (ro_pair_move s.reverse c)).imp (mi_same_move s)
    (Or.imp (mi_same_move s) (mi_same_move s))

theorem mi_grow_move (s : Equivalent Q R) (h : mi_grow Q x) : mi_grow R x := by
  intro A b i g
  obtain ⟨M,z,y,m,xz,zy,ay,fresh⟩ := h A b i fun y a => by
    obtain ⟨D,d,t⟩ := g y a
    exact ⟨D,ro_pair_move s.reverse d,t⟩
  exact ⟨M,z,y,ro_pair_move s m,xz,zy,ay,fun w a row =>
    fresh w a ((s.row z w).mpr row)⟩

theorem mi_binary (st : Start Q e f o) :
    ro_law Q ↔ (∃ x, mi_grow Q x) ∧ mi_two Q := by
  obtain ⟨r,s,_⟩ := sx_dual st
  exact (show ro_law Q ↔ ro_law (Links (Dual Q e true)) from
    ⟨ro_move s,ro_move s.reverse⟩).trans ((mi_joint r).trans (and_congr
    (exists_congr fun _ => ⟨mi_grow_move s.reverse,mi_grow_move s⟩)
    ⟨mi_two_move s.reverse,mi_two_move s⟩))

/-- The central extension test and the classification of symmetric
    incidences are both unmarked. -/
theorem mi_datum :
    sc_datum Q ↔ (∃ e f o, Start Q e f o) ∧ (∃ x, mi_grow Q x) ∧ mi_two Q := by
  refine ro_binary.trans ?_
  constructor
  · rintro ⟨⟨e,f,o,st⟩,law⟩
    exact ⟨⟨e,f,o,st⟩,(mi_binary st).mp law⟩
  rintro ⟨⟨e,f,o,st⟩,tests⟩
  exact ⟨⟨e,f,o,st⟩,(mi_binary st).mpr tests⟩

theorem mi_exact :
    cl_datum K ↔ WholeComparison K ∧ (∃ x, mi_grow (Links K) x) ∧ mi_two (Links K) := by
  refine ro_exact.trans ?_
  constructor
  · rintro ⟨w,l⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    exact ⟨w,(mi_joint r).mp l⟩
  rintro ⟨w,tests⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact ⟨w,(mi_joint r).mpr tests⟩

#print axioms mi_same_move
#print axioms mi_two_move
#print axioms mi_grow_move
#print axioms mi_binary
#print axioms mi_datum
#print axioms mi_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
