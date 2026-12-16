import ReturnSignedJoint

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {G G' : (X → Prop) → X → Prop}

/-- Record the joint test, the classification of bits by the unit
    comparison and the recovery of conjunction, complement and disjunction.
    The recording equivalence is itself included in the statement. -/
theorem sd_record (p : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ (X : Type) (Q : X → X → Prop) (e' f o : X), cx_frame K e Q e' f o →
        (rv_closed K ↔ hr_hit Q e' o ∧ sd_fixed Q e' f o) ∧
        ((∀ U, mc_state Q e' f U →
          sd_eq (mc_sum Q e' f U (mc_point Q e' f e')) U → False) ↔
          ∀ U, mc_pos Q e' f o U → sd_eq (pm_mul Q e' f o U U) U →
            sd_eq U (sd_bit Q e' f o (U e'))) ∧
        (∀ P : Prop, sd_bit Q e' f o P e' ↔ ¬ ¬ P) ∧
        (∀ P B : Prop,
          sd_eq (pm_mul Q e' f o (sd_bit Q e' f o P) (sd_bit Q e' f o B))
            (sd_bit Q e' f o (P ∧ B)) ∧
          sd_eq (mc_sum Q e' f (sd_bit Q e' f o P) (sd_bit Q e' f o (¬ P))) (mc_point Q e' f e') ∧
          sd_eq (mc_sum Q e' f (sd_bit Q e' f o P) (sd_bit Q e' f o B))
            (mc_sum Q e' f (sd_bit Q e' f o (P ∧ B)) (sd_bit Q e' f o (P ∨ B)))) ∧
        (rv_return K → ∀ U, mc_state Q e' f U →
          (pm_live Q e' o (sd_mul Q e' f o U U) ↔
            ∃ V, mc_state Q e' f V ∧
            sd_eq (sd_mul Q e' f o U V) (mc_point Q e' f e') ∧
            sd_eq (sd_mul Q e' f o V U) (mc_point Q e' f e') ∧
            ∀ W, mc_state Q e' f W → sd_eq (sd_mul Q e' f o U W) (mc_point Q e' f e') →
              sd_eq W V))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp p))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  refine ⟨?_,fold⟩
  intro X Q e' f o frame
  have h := frame.1
  have s := frame.2.1
  exact ⟨sd_closed p frame,sd_no_freeze_idem h s,sd_bit_read h s,
    fun P B => ⟨sd_and h s P B,sd_not h s P,sd_or h s P B⟩,
    fun t _ => sd_inverse h s (sd_frame_unbounded p frame t)⟩

#print axioms sd_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
