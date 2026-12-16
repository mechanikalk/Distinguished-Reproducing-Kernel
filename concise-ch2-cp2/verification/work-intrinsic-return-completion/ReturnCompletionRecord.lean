import ReturnCompletionClass
import ReturnCompletionHistory
import ReturnCompletionDecGap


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

/-- The same finite histories already rule out the weaker test. -/
theorem lub_history_decided {S : Nat → X → Prop} (j : cu_history K L e f o S) :
    ¬ lub_test K e := by
  intro c
  obtain ⟨fin,all⟩ := lub_coverage j
  exact lub_dec_uncovered j.2.2.2.1 c S fin all

theorem lub_counter :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧ ¬ lub_test K e ∧ ¬ lub_test C E := by
  obtain ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,h,k,miss,hit,_⟩ := lub_examples
  exact ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,h,k,miss,hit,lub_history_decided h,lub_history_decided k⟩

/-- Record the selected formulas, the conditional comparison and its
    logical and growth restrictions, including the recording equivalences. -/
theorem lub_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (lub_table K e ↔ lub_test K e ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D → lub_test K e →
         (lub_test C E ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
            (∀ y, ∃ x, G x y) ∧ ir_carry G K C)) ∧
       (∀ S : Nat → X → Prop, (∀ n, Batch (S n)) → lub_test K e → ¬ ∀ x, ∃ n, S n x) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨_,_,a,b⟩ := (rf_selection (rf_exist.mpr ⟨e,K,L,h⟩)).mp h
  exact (fold n _).1.mpr ((fold m _).2.mpr ⟨a,b,lub_logic_split h,
    fun _ _ _ _ _ j c => lub_one h j c,fun S fin c => lub_dec_uncovered h c S fin,fold⟩)

#print axioms lub_history_decided
#print axioms lub_counter
#print axioms lub_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
