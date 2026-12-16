import ReturnLocalRead
import ReturnLocalFeedback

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
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

theorem lm_from_datum : lm_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  lm_exact.trans cs_face_single.1

/-- Extract either face from the one reference test, and repeat
    the test on the links of each recovered face. -/
theorem lm_at_unit :
    (∃ o D, lm_test Q e o D) ↔ ∃ K, rf_solution Q e K (cs_face_other K) ∧
      (∀ U, cs_object K U ↔ cs_object (cs_face_other K) U) ∧
      (∃ a M, lm_test (Links K) e a M) ∧
      (∃ b N, lm_test (Links (cs_face_other K)) e b N) := by
  constructor
  · rintro ⟨o,D,v⟩
    have p := lm_respond v
    have h := cs_face_replace p (fun _ _ _ => Iff.rfl) (cs_face_independent p).1
    obtain ⟨a,b,_⟩ := rf_again h
    exact ⟨_,h,fun U => (cs_object_read h U).1,lm_readback a,lm_readback b⟩
  rintro ⟨_,h,_⟩
  exact lm_readback h

theorem lm_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∃ o D, lm_test Q e o D ∧ Equivalent (ProbeHit Q D) (Links K) ∧
        lm_echo (ProbeHit Q D) e (Dual (ProbeHit Q D) e true)) ∧
      (∃ a M, lm_test (Links K) e a M) ∧ (∃ b N, lm_test (Links L) e b N) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), lm_datum R ↔ pj_datum R) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop),
        rf_solution R E A B ↔ (∃ O D, lm_test R E O D) ∧
          Agree A (Dual R E true) ∧ Agree B (Dual R E false)) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  obtain ⟨o,D,u⟩ := lm_readback h
  obtain ⟨p,q,_,_,a,b⟩ := rf_again h
  exact ⟨⟨o,D,u,(lm_output u h).1,(lm_return_iff.mp u).2.2.2.2.2⟩,
    lm_readback p,lm_readback q,a,b,fun _ _ => lm_exact,fun _ _ _ _ _ => lm_selection,fold⟩

#print axioms lm_from_datum
#print axioms lm_at_unit
#print axioms lm_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
