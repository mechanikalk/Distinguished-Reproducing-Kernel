import ReturnOneRecovery
import ReturnBareModels
import HistoricalEqualityBoundary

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
theorem op_exists :
    ∃ (X : Type) (Q : X → X → Prop), Concise.ContactInput.phase Q ∧
      ∃ e K L, rf_solution Q e K L ∧
        pure_record K (pure_record L (Concise.ContactInput.phase Q)) := by
  obtain ⟨X,Q,h,_⟩ := ls_exists
  have ok := op_equivalent.mpr h
  exact ⟨X,Q,ok,op_register.mp ok⟩

/-- Even allowing the carrier, relation, mark and tables all to vary,
    a recorded proposition has exactly its original proof obligation. -/
theorem op_recorded {Z : Prop} :
    (∃ (X : Type) (Q : X → X → Prop), ∃ e K L,
      rf_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔ Z := by
  constructor
  · rintro ⟨_,_,_,_,_,_,rec⟩
    exact pure_read_both rec
  intro h
  obtain ⟨X,Q,ok,_⟩ := op_exists
  exact ⟨X,Q,op_strength.mpr ⟨ok,h⟩⟩

universe u v

/-- One historical generated equality, if recovered in any solution,
    would already provide dependent function extensionality. -/
theorem op_historical {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}
    (h : ∃ (X : Type) (Q : X → X → Prop), ∃ e K L,
      rf_solution Q e K L ∧ pure_record K (pure_record L HistoricalEqualityBoundary.CrossAux.{u,v}))
    (pointwise : ∀ x, f x = g x) : f = g :=
  HistoricalEqualityBoundary.requires_extensionality ((op_recorded (Z := HistoricalEqualityBoundary.CrossAux.{u,v})).mp h) pointwise

/-- The growing example admits distinguishing motions. None passes. -/
theorem op_failure :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop),
      ls_partial Q e o f M D ∧ (∃ P, op_phase Q e P) ∧
      (∀ P, op_phase Q e P → ¬ op_cycle Q e o P) ∧
      ¬ Concise.ContactInput.phase Q ∧ (∀ a K L, ¬ rf_solution Q a K L) ∧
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
  obtain ⟨X,Q,e,o,f,M,D,p,_,bad,no,grow⟩ := ls_failure
  exact ⟨X,Q,e,o,f,M,D,p,(op_independent p).1,
    fun _ phase cy => bad ((op_exact (ls_partial_frame p) phase).mp cy),
    fun h => bad (op_equivalent.mp h),no,grow⟩

#print axioms op_exists
#print axioms op_recorded
#print axioms op_historical
#print axioms op_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
