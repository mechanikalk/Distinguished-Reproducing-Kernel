import ReturnReflexSolution
import ReturnReflexRigidity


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

/-- Record both the recovered tables and the universal recovery
    statements at arbitrary finite depths in both tables. -/
theorem rf_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (rf_solution Q e K L ∧ rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
       Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y), rf_law R i j ↔ ev_law R i j) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y), rf_law R i j →
         (∃ A, rf_exact R A) ∧
         (∀ A, rf_exact R A → ∀ x y, R x y ↔ rf_silent_image R (A x y)) ∧
         (∀ b T, rf_standard R T i b → ∀ x y u v, T x y u v ↔ ev_link R x y u v) ∧
         (∀ B C, rf_observe R i B C ↔ Agree B (Dual R i true) ∧ Agree C (Dual R i false))) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have t := ev_solution_iff.mp (rf_solution_iff.mp h)
  obtain ⟨a,b,_,_,q,s⟩ := rf_again h
  obtain ⟨_,_,pos,neg⟩ := (rf_selection (rf_exist.mpr ⟨_,_,_,h⟩)).mp h
  refine (po_fold t n _).1.mpr ((po_fold t m _).2.mpr
    ⟨h,a,b,pos,neg,q,s,fun _ _ _ _ => rf_law_iff,?_,po_fold t⟩)
  intro Y R i j g
  obtain ⟨_,tests,actions,tables⟩ := rf_rigid g
  exact ⟨(rf_signed g).1,fun _ r x y => (actions _ r x y).1,
    fun _ _ r => (tests _ _ r).2.1,tables⟩

#print axioms rf_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
