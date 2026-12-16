import ReturnReflexExamples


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
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

/-- Each output column has a single input column that reproduces its
    comparison at every row moved by D. -/
def tn_column (Q D : X → X → Prop) :=
  ∀ v, ∃ y, ∀ {x u}, D x u → ev_link Q x y u v

/-- A turn preserves all probe readings. Apply its uniform scale to
    a preimage of the chosen column, then exchange the two arguments. -/
theorem tn_column_of (h : ev_input Q e o) (d : sc_turn Q D) : tn_column Q D := by
  obtain ⟨f,st⟩ := ev_forward h
  have p := st.1.spine
  have ab : Abelian Q e f := ev_commute p h.2.2.2
  have probe := (sx_symmetry st D).mp (((sc_symmetries st).1 D).mp d)
  have m : ev_pull Q D := by
    refine ⟨d.1,?_⟩
    intro v
    obtain ⟨j,jv⟩ := d.2.1 v
    exact ⟨j,fun xu => probe.2.2 xu jv⟩
  obtain ⟨_,_,⟨_,dil,_,effect⟩,_⟩ := ev_uniform p ab m
  intro v
  obtain ⟨j,jv⟩ := d.2.1 v
  obtain ⟨y,jy⟩ := dil.total j
  exact ⟨y,fun xu => ev_swap (ev_reverse (effect jv xu jy rfl))⟩

#print axioms tn_column
#print axioms tn_column_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
