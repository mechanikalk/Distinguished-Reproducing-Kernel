import ReturnBisectBridge
import ReturnBisectUnit
import ReturnBisectRise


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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- No external index type, field, origin, unit or second table
    occurs on the left. This is an equivalence of tests. -/
theorem dy_table_iff (h : rf_solution Q e K L) : dy_intrinsic K ↔ lim_table K e := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  exact (dy_unmark h).trans ((dy_frame h u).trans
    ((dy_equiv u.1 u.2.1).trans (lim_frame h u).symm))

theorem dy_joint (h : rf_solution Q e K L) : dy_intrinsic K ↔ lim_joint K L e :=
  (dy_table_iff h).trans (lim_joint_iff h).symm

theorem dy_split (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    dy_intrinsic K ↔ lim_ready K e ∧ dy_zero_test R E :=
  (dy_table_iff h).trans ((lim_split h).trans
    (and_congr Iff.rfl (dy_decisions u.2.1).symm))

theorem dy_cost (h : rf_solution Q e K L) (test : dy_intrinsic K) : lim_wlpo := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  exact dy_logic u.2.1 ((dy_chain_iff u.1 u.2.1).mp
    ((dy_frame h u).mp ((dy_unmark h).mp test)))

#print axioms dy_table_iff
#print axioms dy_joint
#print axioms dy_split
#print axioms dy_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
