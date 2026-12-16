import ReturnExtLaw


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

variable {U V : X → X → Prop}
variable {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}

theorem ex_one_move (s : Equivalent Q D) (h : ex_once Q) : ex_once D := by
  intro M N m x y xy
  obtain ⟨U,V,T,z,b,g,d,w⟩ := h M N (ro_pair_move s.reverse m) x y xy
  exact ⟨U,V,T,z,b,ro_pair_move s g,ro_pair_move s d,w⟩

theorem ex_move (s : Equivalent Q D) (h : ex_twice Q) : ex_twice D := by
  intro M N m x y xy
  obtain ⟨U,V,T,z,b,g,⟨C,c,hc⟩,w⟩ := h M N (ro_pair_move s.reverse m) x y xy
  exact ⟨U,V,T,z,b,ro_pair_move s g,⟨C,ro_pair_move s c,hc⟩,w⟩

theorem ex_binary (st : Start Q e f o) : ex_twice Q ↔ ro_law Q := by
  obtain ⟨r,s,_⟩ := sx_dual st
  exact (show ex_twice Q ↔ ex_twice (Links (Dual Q e true)) from
    ⟨ex_move s,ex_move s.reverse⟩).trans ((ex_law r).trans ⟨ro_move s.reverse,ro_move s⟩)

theorem ex_datum :
    sc_datum Q ↔ (∃ e f o, Start Q e f o) ∧ ex_twice Q := by
  refine ro_binary.trans ?_
  constructor
  · rintro ⟨⟨e,f,o,st⟩,law⟩
    exact ⟨⟨e,f,o,st⟩,(ex_binary st).mpr law⟩
  rintro ⟨⟨e,f,o,st⟩,h⟩
  exact ⟨⟨e,f,o,st⟩,(ex_binary st).mp h⟩

theorem ex_table : cl_datum K ↔ WholeComparison K ∧ ex_twice (Links K) := by
  refine ro_exact.trans ?_
  constructor
  · rintro ⟨w,law⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    exact ⟨w,(ex_law r).mpr law⟩
  rintro ⟨w,h⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact ⟨w,(ex_law r).mp h⟩

#print axioms ex_one_move
#print axioms ex_move
#print axioms ex_binary
#print axioms ex_datum
#print axioms ex_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
