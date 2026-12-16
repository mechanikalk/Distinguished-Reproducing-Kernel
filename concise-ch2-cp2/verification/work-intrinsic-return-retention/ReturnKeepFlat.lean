import ReturnShiftSelection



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


variable {L A B : X → X → X → Prop}
variable {T : X → Prop}

/-- A self-link at a constant output would violate irreflexivity.
    Therefore the edge test always uses its direct branch. -/
theorem kp_flat (g : Expansion Q L e f o T) : Equivalent (TableEdges L) Q := by
  have noPole : ¬ Pole L := by
    rintro ⟨_,z,_,edge⟩
    exact Polar.clean g.spine g.contact z ((g.edges z z).mpr edge)
  intro x y
  exact ⟨fun edge => (g.edges x y).mpr (edge.resolve_left (fun h => noPole h.1)).2,
    fun hit => .inr ⟨noPole,(g.edges x y).mp hit⟩⟩

/-- A zero output anywhere on the origin row would make the origin
    incident to the corresponding column. -/
theorem kp_live (g : Expansion Q L e f o T) (row : ConstantRow L o z) : ¬ Origin Q z :=
  fun hz => g.spine.origin o ((g.zero_label o o).mpr (g.spine.pin hz ▸ row o))

#print axioms kp_flat
#print axioms kp_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
