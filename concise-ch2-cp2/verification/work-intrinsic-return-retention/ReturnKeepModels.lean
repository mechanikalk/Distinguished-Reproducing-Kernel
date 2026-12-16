import ReturnKeepCore
import ReturnShiftModels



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


/-- A countably enumerated example satisfies even the reversal test.
    Both replies reproduce the original kernel from a strict subtable. -/
theorem kp_model :
    ∃ (X : Type) (K L A : X → X → X → Prop) (e f o : X),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ ReturnsAt K e f o ∧
      kp_loop (kp_seed (Links K) e o) L A ∧ Agree L K ∧ Agree A K ∧
      Subtable (kp_seed (Links K) e o) L ∧ ¬ Subtable L (kp_seed (Links K) e o) ∧
      ptl_cells A ∧ ir_datum (Links K) := by
  obtain ⟨X,K,_,e,f,o,num,g,_,full,_⟩ := kc_full_model
  have r := datum_returns_at (kc_trial_iff.mp g).1
  obtain ⟨L,A,h,l,a,sub,miss⟩ := kp_start_run r
  exact ⟨X,K,L,A,e,f,o,num,r,h,l,a,sub,miss,
    (kp_cells (kp_returns h) (kp_link_eq a).reverse).mp ⟨r.thin,full⟩,full⟩

/-- The same sparse recurrence, common unit and distinct paired kernels
    are possible while the reversal test fails. -/
theorem kp_gap :
    ∃ (X : Type) (K L A : X → X → X → Prop) (e f o : X),
      kp_loop (kp_seed (Links K) e o) L A ∧ Agree L K ∧ Agree A K ∧
      Subtable (kp_seed (Links K) e o) L ∧ ¬ Subtable L (kp_seed (Links K) e o) ∧
      Partners K (sh_table K) e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table (sh_table K)) K ∧ ¬ Agree K (sh_table K) ∧
      ¬ ptl_cells A ∧ ¬ ir_datum (Links K) := by
  obtain ⟨X,K,e,f,o,_,du,un,twice,sep,_,_,bad⟩ := sh_gap
  have r := datum_returns_at du.1
  obtain ⟨L,A,h,l,a,sub,miss⟩ := kp_start_run r
  exact ⟨X,K,L,A,e,f,o,h,l,a,sub,miss,du,un,twice,sep,
    fun cells => bad ((kp_cells (kp_returns h) (kp_link_eq a).reverse).mpr cells).2,bad⟩

#print axioms kp_model
#print axioms kp_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
