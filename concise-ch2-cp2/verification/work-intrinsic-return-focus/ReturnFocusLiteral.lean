import ReturnFocusPlain
import ReturnFocusSolution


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

/-- Kernel conversion checks the output of the formula renderer.
    No extensionality principle identifies the two propositions. -/
theorem fc_literal : fc_plain Q = fc_sentence Q := rfl

theorem fc_equivalence : fc_plain Q ↔ ir_datum Q := fc_datum

theorem fc_complete_table : fc_plain Q ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  fc_rebuild

/-- Both signs of reconstruction and recording of the starting
    sentence and its recovery rule at each finite stage. -/
theorem fc_fold (h : fc_plain Q) :
    ∃ e o, let K := Dual Q e true
      fc_basis Q e o ∧ Equivalent Q (Links K) ∧ fc_plain (Links K) ∧
      Agree (Seed.Rebuild K) K ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
      Agree (ReadQ K) (Projective.quadrance Q e true) ∧
      Agree (ReadS K) (Projective.spread Q e true) ∧
      ∀ n, fold_record K n (fc_plain Q ∧ fc_plain (Links K) ∧
        (∀ (Y : Type) (R : Y → Y → Prop), fc_plain R ↔ ir_datum R) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)) := by
  obtain ⟨e,o,t⟩ := (show fc_sentence Q from h)
  obtain ⟨g,c⟩ := fc_iff.mp t
  obtain ⟨eq,u,r,a,q,s,_⟩ := fc_feedback t
  have again : fc_plain (Links (Dual Q e true)) := (show fc_sentence _ from ⟨e,o,u⟩)
  have law := ir_reproduce g c
  exact ⟨e,o,t,eq,again,r,a,q,s,fun n => (ir_fold law n _).mpr
    ⟨h,again,fun _ _ => fc_equivalence,ir_fold law⟩⟩

theorem fc_exists : ∃ (Y : Type) (R : Y → Y → Prop), fc_plain R := by
  obtain ⟨Y,R,e,o,t,_⟩ := fc_example
  exact ⟨Y,R,(show fc_sentence R from ⟨e,o,t⟩)⟩

#print axioms fc_literal
#print axioms fc_equivalence
#print axioms fc_complete_table
#print axioms fc_fold
#print axioms fc_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
