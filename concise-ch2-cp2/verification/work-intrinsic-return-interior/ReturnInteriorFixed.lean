import ReturnInteriorRun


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

/-- Ordinary expansion checks every finite batch against a reply.
    The second clause compares the attainable sets on the interior.
    No marks, scalar parameters or choice of geometric family occur. -/
def it_law (K : X → X → X → Prop) :=
  (∃ L, FullReply K L ∧ Expands K L) ∧ it_patch K (UnitInterior (Links K))

theorem it_fixed : it_law K ↔ cl_datum K := by
  apply Iff.trans _ cl_exact.symm
  constructor
  · rintro ⟨rep,patch⟩
    have whole := one_reply.mpr rep
    obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
    exact ⟨whole,(it_ball_iff r).mp patch⟩
  rintro ⟨whole,full⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  exact ⟨one_reply.mp whole,(it_ball_iff r).mpr full⟩

theorem it_raw : it_law K ↔ (∃ L, FullReply K L ∧ Expands K L) ∧ it_copy K := by
  apply it_fixed.trans
  apply cl_exact.trans
  constructor
  · rintro ⟨whole,full⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
    exact ⟨one_reply.mp whole,(it_copy_iff r).mpr full⟩
  rintro ⟨rep,copy⟩
  have whole := one_reply.mpr rep
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  exact ⟨whole,(it_copy_iff r).mp copy⟩

/-- This one-table test uses separated names. Arbitrary aliases
    are handled by the row correspondence in it_run. -/
theorem it_link : it_law K ↔ Thin (Links K) ∧ ∃ e L, it_run (Links K) e K L :=
  it_fixed.trans (ir_table_iff.trans (and_congr Iff.rfl it_table))

theorem it_motion (h : fj_cell Q e o K) :
    (it_law K ↔ fj_twice Q e o) ∧
    (fj_twice Q e o ↔ it_patch K (UnitInterior (Links K))) ∧
    (it_law K ↔ fj_datum Q) := by
  obtain ⟨_,r,eq,two⟩ := it_answer h
  have law : it_law K ↔ cl_full K :=
    it_fixed.trans (cl_exact.trans ⟨And.right,fun full => ⟨(fj_answers h).2.2.1,full⟩⟩)
  exact ⟨law.trans two.symm,two.trans (it_ball_iff r).symm,law.trans eq.symm⟩

theorem it_record (h : it_law K) (n : Nat) :
    fold_record K n
      (it_law K ∧ it_patch K (UnitInterior (Links K)) ∧ it_copy K ∧
       (∃ e L, it_run (Links K) e K L ∧ it_run (Links L) e K L ∧
         Agree K (Dual (Links K) e true) ∧ Agree L (Dual (Links K) e false)) ∧
       (∀ (Y : Type) (A : Y → Y → Y → Prop),
         it_law A ↔ Thin (Links A) ∧ ∃ i B, it_run (Links A) i A B) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y) (A : Y → Y → Y → Prop),
         fj_cell R i j A → (fj_twice R i j ↔ it_patch A (UnitInterior (Links A)))) ∧
       (∀ j P, fold_record K j P ↔ P)) := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp (it_fixed.mp h).1
  obtain ⟨_,e,L,run⟩ := it_link.mp h
  obtain ⟨q,_,next,_⟩ := it_again run
  obtain ⟨_,_,formula⟩ := (it_selection q).mp run
  exact fold_write r n _ ⟨h,h.2,(it_raw.mp h).2,⟨e,L,run,next,formula⟩,
    fun _ _ => it_link,fun _ _ _ _ _ g => (it_motion g).2.1,
    fun j P => ⟨fold_read j P,fold_write r j P⟩⟩

#print axioms it_law
#print axioms it_fixed
#print axioms it_raw
#print axioms it_link
#print axioms it_motion
#print axioms it_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
