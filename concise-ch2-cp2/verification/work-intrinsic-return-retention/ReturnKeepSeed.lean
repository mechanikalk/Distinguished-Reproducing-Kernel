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


/-- Incidences and one unit row only. -/
def kp_seed (Q : X → X → Prop) (e o x y z : X) :=
  (Q x y ∧ z=o) ∨ (x=o ∧ z=e)

theorem kp_seed_row (p : Spine Q e f o) :
    ConstantRow (kp_seed Q e o) x z ↔ x=o ∧ z=e := by
  refine ⟨fun h => (h o).resolve_left (fun k => p.origin x (p.symmetric k.1)),?_⟩
  exact fun k _ => .inr k

theorem kp_seed_edge (p : Spine Q e f o) : Equivalent Q (KernelEdges (kp_seed Q e o)) := by
  intro x y
  constructor
  · exact fun h => ⟨o,e,.inl ⟨h,rfl⟩,(kp_seed_row p).mpr ⟨rfl,rfl⟩⟩
  rintro ⟨z,w,h,row⟩
  have zo := ((kp_seed_row p).mp row).1
  exact (h.resolve_right (fun k => p.unit ((k.2.symm.trans zo).symm ▸ p.origin))).1

theorem kp_seed_links (p : Spine Q e f o) : Equivalent Q (Links (kp_seed Q e o)) :=
  fun x y => ⟨fun h => .inl ((kp_seed_edge p x y).mp h),
    fun h => h.elim (kp_seed_edge p x y).mpr (fun r => p.symmetric ((kp_seed_edge p y x).mpr r))⟩

#print axioms kp_seed
#print axioms kp_seed_row
#print axioms kp_seed_edge
#print axioms kp_seed_links
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
