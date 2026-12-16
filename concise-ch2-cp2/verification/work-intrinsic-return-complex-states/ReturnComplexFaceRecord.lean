import ReturnComplexFaceTransport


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

/-- The mutual recovery, original-label action and the rules for
    changing face and recording them at arbitrary finite depths. -/
theorem cs_face_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree (cs_face_other K) L ∧ Agree (cs_face_other L) K ∧
       (∀ x y z, (L x y z ↔ cs_face_turn (Links K) e K x y z) ∧
         (K x y z ↔ cs_face_turn (Links L) e L x y z)) ∧
       (∀ x y a b z, cs_face_neg Q x a → cs_face_neg Q y b →
         (K x y z ↔ K a b z) ∧ (L x y z ↔ L a b z)) ∧
       (∀ z, bs_open (Links K) L z ↔
         ∃ a, bs_open (Links K) K a ∧ Projective.inverse (Links K) e a z) ∧
       cs_face_valid K ∧ cs_face_valid L ∧
       (∀ U : X → X → X → Prop, cs_face_valid U →
         cs_face_valid (cs_face_other U) ∧ Agree (cs_face_other (cs_face_other U)) U ∧
         ¬ Agree (cs_face_other U) U ∧ (Pole U ↔ ¬ Pole (cs_face_other U))) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨kl,lk⟩ := cs_face_independent h
  obtain ⟨p,q,_⟩ := rf_again h
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  refine ⟨kl,lk,fun x y z => ⟨((cs_face_both p).1 x y z).symm,
    ((cs_face_both q).2 x y z).symm⟩,fun _ _ _ _ z t u => cs_face_simultaneous h t u z,
    fun z => (cs_face_range h z).1,cs_face_valid_iff.mpr ⟨Q,e,L,.inl h⟩,
    cs_face_valid_iff.mpr ⟨Q,e,K,.inr h⟩,?_,fold⟩
  intro U v
  obtain ⟨a,b,c,d,_⟩ := cs_face_cycle v
  exact ⟨a,b,c,d⟩

#print axioms cs_face_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
