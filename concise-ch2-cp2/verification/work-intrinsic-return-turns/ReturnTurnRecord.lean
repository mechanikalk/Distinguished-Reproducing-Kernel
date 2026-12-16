import ReturnTurnCriterion
import ReturnTurnChoice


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

variable {U V G H : X → X → Prop}

/-- A universal claim of a single orbit of solutions is equivalent to
    this purely relational claim about every two admissible inputs. -/
theorem tn_universal :
    (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop),
      pj_datum Q → pj_datum R → ∃ D, Bridge Q R D ∨ Bridge Q (po_other R) D) ↔
    (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e : X) (a : Y) K L C F, rf_solution Q e K L → rf_solution R a C F →
      ∃ D : X → Y → Prop, (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
        ir_carry D K C ∧ ir_carry D L F) := by
  constructor
  · intro all _ _ _ _ _ _ _ _ _ _ h j
    exact (tn_remaining h j).mp (all _ _ _ _ (rf_exist.mpr ⟨_,_,_,h⟩) (rf_exist.mpr ⟨_,_,_,j⟩))
  intro all X Y Q R p q
  obtain ⟨_,_,_,h⟩ := rf_exist.mp p
  obtain ⟨_,_,_,j⟩ := rf_exist.mp q
  exact (tn_remaining h j).mpr (all X Y Q R _ _ _ _ _ _ h j)

/-- The recorded assertions include the criterion with arbitrary comparison
    type and both directions of the turn test. -/
theorem tn_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (a : Y) C F, rf_solution R a C F →
        ((∃ D, Bridge Q R D ∨ Bridge Q (po_other R) D) ↔
         ∃ D : X → Y → Prop, (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
           ir_carry D K C ∧ ir_carry D L F)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (a b : Y), tn_input R a b →
        (∀ D, sc_turn R D ↔ Bridge R R D ∧ tn_column R D) ∧
        (∀ C F, rf_observe R a C F ↔ Agree C (Dual R a true) ∧ Agree F (Dual R a false))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have t := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  exact (t n _).1.mpr ((t m _).2.mpr
    ⟨(rf_again h).1,(rf_again h).2.1,fun _ _ _ _ _ j => tn_remaining h j,
      fun _ _ _ _ g => ⟨fun _ => tn_turn_iff g,(tn_choice g).2.2.1⟩,t⟩)

#print axioms tn_universal
#print axioms tn_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
