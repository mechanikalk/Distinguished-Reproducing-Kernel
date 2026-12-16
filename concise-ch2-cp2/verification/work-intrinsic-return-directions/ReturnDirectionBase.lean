import ReturnInteriorFixed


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

/-- Two changes of names, one in each slot, preserving the whole
    table in both orders. No condition is imposed on directions. -/
def dr_pair (K : X → X → X → Prop) (M N : X → X → Prop) :=
  Covers M ∧ Covers N ∧
    ∀ {x y u v}, M x u → N y v → ∀ z, (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z)

/-- Some live point stays on its direction. -/
def dr_ray (Q : X → X → Prop) (M : X → X → Prop) :=
  ∃ x y, ¬ Origin Q x ∧ M x y ∧ Radial Q x y

theorem dr_reverse (p : dr_pair K M N) : dr_pair K N M :=
  ⟨p.2.1,p.1,fun b a z => ⟨(p.2.2 a b z).2,(p.2.2 a b z).1⟩⟩

theorem dr_inv (p : dr_pair K M N) : dr_pair K (Reverse M) (Reverse N) :=
  ⟨p.1.swap,p.2.1.swap,fun a b z => ⟨(p.2.2 a b z).1.symm,(p.2.2 a b z).2.symm⟩⟩

theorem dr_edge (p : dr_pair K M N) (mx : M x u) (ny : N y v) :
    Links K x y ↔ Links K u v :=
  or_congr (exists_congr fun z => exists_congr fun _ => and_congr (p.2.2 mx ny z).1 Iff.rfl)
    (exists_congr fun z => exists_congr fun _ => and_congr (p.2.2 mx ny z).2 Iff.rfl)

#print axioms dr_pair
#print axioms dr_ray
#print axioms dr_reverse
#print axioms dr_inv
#print axioms dr_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
