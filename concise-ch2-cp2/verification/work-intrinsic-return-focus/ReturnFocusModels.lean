import ReturnFocusSolution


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

/-- The two point formulas distinguish the two independent
    obstructions even with actual returning models. -/
theorem fc_real :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (a b z : Y) (_r : ReturnsAt T a b z),
      fc_points (Links T) a z ∧ ¬ fc_double (Links T) a ∧
        ¬ fc_basis (Links T) a z := by
  obtain ⟨Y,T,a,b,z,r,heat,_,bad,_⟩ := ct_real
  have no := fun h => bad ((fc_point_pair r).mp h)
  exact ⟨Y,T,a,b,z,r,(fc_point_heat r).mpr heat,no,fun h => no ((fc_balance r).mp h).2⟩

theorem fc_gap :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (a b z : Y) (_r : ReturnsAt T a b z),
      fc_double (Links T) a ∧ Expands T T ∧ History.Continues T a b z ∧
        ¬ fc_points (Links T) a z ∧ ¬ fc_basis (Links T) a z := by
  obtain ⟨Y,T,a,b,z,r,pair,grow,hist,miss,_⟩ := ct_gap
  have no : ¬ fc_points (Links T) a z := by
    intro h
    obtain ⟨w,t⟩ := (fc_point_heat r).mp h a
    exact miss w t
  exact ⟨Y,T,a,b,z,r,(fc_point_pair r).mpr pair,grow,hist,no,fun h => no ((fc_balance r).mp h).1⟩

#print axioms fc_real
#print axioms fc_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
