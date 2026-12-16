import ReturnPointTests
import ReturnPointObstruction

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

variable {M N H J : X → X → Prop}

/-- Any instance yields an incidence-equivalent table retaining all
    local square tests and both endpoint uniqueness tests, for which
    no mark admits the original solution. -/
theorem pt_obstruction (h : Concise.ContactInput.squares Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O F : Y)
      (M D : Y → Y → Prop),
      Bridge Q R G ∧ pt_endpoints R E O F M D ∧ ¬ Concise.ContactInput.squares R ∧
      ∀ a K L, ¬ rf_solution R a K L := by
  obtain ⟨e,o,M,f,D,w⟩ := ls_literal.mp h
  exact ⟨pt_names e o,_,_,_,_,_,_,_,pt_bridge e o Q,pt_tests w,
    pt_no_squares w,pt_no_solution w⟩

#print axioms pt_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
