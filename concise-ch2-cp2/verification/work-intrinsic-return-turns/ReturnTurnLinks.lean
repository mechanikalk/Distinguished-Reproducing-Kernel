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

variable {U V G H : X → X → Prop}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E : Y} {C F : Y → Y → Y → Prop}

/-- Reading the contact predicate from a table respects every total,
    onto correspondence, even with aliases on either side. -/
theorem tn_edge (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (p : ir_carry T K C) {i j : Y} (xi : T x i) (yj : T y j) :
    KernelEdges K x y → KernelEdges C i j := by
  rintro ⟨z,w,hit,all⟩
  obtain ⟨a,za⟩ := left z
  obtain ⟨b,wb⟩ := left w
  refine ⟨a,b,(p xi yj za).mp hit,?_⟩
  intro t
  obtain ⟨s,st⟩ := right t
  exact (p za st wb).mp (all s)

theorem tn_links (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (p : ir_carry T K C) : Bridge (Links K) (Links C) T := by
  have back : ir_carry (Reverse T) C K := fun a b c => (p a b c).symm
  refine ⟨left,right,?_⟩
  intro x y i j xi yj
  exact ⟨Or.imp (tn_edge left right p xi yj) (tn_edge left right p yj xi),
    Or.imp (tn_edge right left back xi yj) (tn_edge right left back yj xi)⟩

#print axioms tn_edge
#print axioms tn_links
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
