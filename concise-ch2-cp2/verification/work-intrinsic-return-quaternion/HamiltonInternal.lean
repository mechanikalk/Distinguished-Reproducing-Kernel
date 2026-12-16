import HamiltonTables
import HamiltonTrial

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open Concise.TransverseLab Concise.Hamilton Concise.FieldModel.Euclid

/-- This counterexample is independent of all scalar assumptions.
The state at time n has two disjoint lists of n+1 labels. Each
new orbit point has a contact in the previous state. -/
theorem hqm_internal :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      pmx_base Q e o M ∧ rg_recur Q M ∧
      (∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t) ∧
      ¬ pmx_datum Q ∧ (∀ a K L, ¬ rf_solution Q a K L) ∧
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
  have b := contact_base (F:=Hamilton.H Line)
  exact ⟨_,_,_,_,_,pmx_restore b,no_fixed,cpx_witness b no_fixed,
    fun ok => (obstruction order_matters).2.2 (pmx_contact_iff.mp ok),hqm_no_solution,
    hqm_tables hqm_unital⟩

#print axioms hqm_internal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
