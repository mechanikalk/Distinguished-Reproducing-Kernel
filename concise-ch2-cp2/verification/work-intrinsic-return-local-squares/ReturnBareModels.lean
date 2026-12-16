import ReturnBareLiteral
import ReturnBarePartial
import ReturnSingleFailure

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- Concrete existence uses the separately constructed carrier. -/
theorem ls_exists :
    ∃ (X : Type) (Q : X → X → Prop), Concise.ContactInput.squares Q ∧
      ∃ e K L, rf_solution Q e K L ∧
        pure_record K (pure_record L (Concise.ContactInput.squares Q)) := by
  obtain ⟨X,Q,h⟩ := sgl_exists
  have ok := ls_equivalent.mpr h
  exact ⟨X,Q,ok,ls_register.mp ok⟩

/-- The earlier growing example passes every requirement except
    repetition. It has no solution at any alternative mark. -/
theorem ls_failure :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop),
      ls_partial Q e o f M D ∧ ¬ ls_cycle Q e o ∧
      ¬ Concise.ContactInput.squares Q ∧ (∀ a K L, ¬ rf_solution Q a K L) ∧
      ∃ (x y : Nat → X) (S : Nat → X → Prop),
      x 0 = o ∧ (∀ n, M (x n) (x (n+1))) ∧
      (∀ j n, x j = x n → j=n) ∧ (∀ j n, y j = y n → j=n) ∧
      (∀ j n, x j ≠ y n) ∧ (∀ j n, Q (x j) (y n) ↔ j=n+1) ∧
      (∀ n z, S n z ↔ ∃ j, j ≤ n ∧ (z=x j ∨ z=y j)) ∧
      ∀ n, (∀ z, S n z → S (n+1) z) ∧
        (∀ z, (S (n+1) z ∧ ¬ S n z) ↔ z=x (n+1) ∨ z=y (n+1)) ∧
        (∀ v w, S n v → S n w →
          ((S (n+1) v ∧ S (n+1) w ∧ Q v w) ↔
           (S n v ∧ S n w ∧ Q v w))) ∧
        ¬ S n (x (n+1)) ∧ S n (y n) ∧ Q (x (n+1)) (y n) := by
  obtain ⟨X,Q,e,o,M,fr,_,_,_,bad,no,grow⟩ := sgl_failure
  obtain ⟨f,D,p⟩ := ls_partial_of fr
  exact ⟨X,Q,e,o,f,M,D,p,fun t => bad ((ls_cycle_iff fr).mp t),
    fun t => bad (ls_equivalent.mp t),no,grow⟩

#print axioms ls_exists
#print axioms ls_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
