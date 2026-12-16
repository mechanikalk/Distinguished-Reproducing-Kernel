import ReturnInteriorHistory
import ReturnForcedExamples
import ReturnNextInfiniteEntry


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

/-- A single finite-stage history exhausts the carrier. All the
    local comparison laws hold on it at once, at every stage. -/
theorem it_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e : X) (A : Nat → X → Prop),
      it_law K ∧ it_run (Links K) e K L ∧ it_run (Links L) e K L ∧
      (∀ b, it_patch K (it_below K b)) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧
        ∀ b, it_step K (it_below K b) (A n) (A (n+1))) ∧
      (∀ n, fold_record K n (it_law K ∧ it_copy K ∧
        (∀ (Y : Type) (B : Y → Y → Y → Prop),
          it_law B ↔ Thin (Links B) ∧ ∃ i C, it_run (Links B) i B C) ∧
        (∀ j P, fold_record K j P ↔ P))) := by
  obtain ⟨X,K,_,_,_,_,_,_,_,A,r,_,_,_,_,_,_,_,_,_,cover,grow⟩ := nx_inf_example
  obtain ⟨B,zero,all,next⟩ := it_even r A cover (fun n => (grow n).2.1)
  have law := it_history r r.spine.unit (Range.reflexive r _) B (fun x => by
    obtain ⟨m,seen⟩ := all _ (Release.single x)
    exact ⟨m,seen _ (Nat.le_refl m) x rfl⟩) (fun n => (next n).2 _)
  obtain ⟨_,e,L,t⟩ := it_link.mp law
  have full := (it_copy_iff r).mp (it_raw.mp law).2
  have finite (n) : Batch (B n) := by
    cases n with
    | zero => exact zero.symm ▸ (grow 0).1
    | succ n => exact (next n).1.1
  exact ⟨X,K,L,e,B,law,t,(it_again t).2.2.1,it_open r full,all,fun n => ⟨finite n,next n⟩,
    fun n => fold_write r n _ ⟨law,(it_raw.mp law).2,fun _ _ => it_link,
      fun j P => ⟨fold_read j P,fold_write r j P⟩⟩⟩

/-- Ordinary finite expansion and a consistent unit across all
    evaluations can hold while every nontrivial local test fails. -/
theorem it_gap_closed :
    ∃ (X : Type) (Q : X → X → Prop) (K : X → X → X → Prop) (e o : X),
      fj_cell Q e o K ∧ Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ Expands K K ∧ (∃ L, FullReply K L ∧ Expands K L) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      (∀ b, ¬ Origin (Links K) b → Range.Precedes K b e →
        ¬ it_patch K (it_below K b) ∧
        ¬ ∃ A : Nat → X → Prop, (∀ x, ∃ n, A n x) ∧
          ∀ n, it_step K (it_below K b) (A n) (A (n+1))) ∧
      ¬ it_patch K (UnitInterior (Links K)) ∧ ¬ it_copy K ∧ ¬ fj_twice Q e o ∧ ¬ fj_datum Q := by
  obtain ⟨X,Q,e,o,K,cell,w,pos,neg,un,_,single,_,_,bad,no,_⟩ := fj_gap_closed
  obtain ⟨_,r,eq,_⟩ := it_answer cell
  have fail : ¬ cl_full K := fun full => no (eq.mpr full)
  refine ⟨X,Q,K,e,o,cell,pos,neg,un,expands w (fun _ _ _ => Iff.rfl),one_reply.mp w,single,?_,
    fun g => fail ((it_ball_iff r).mp g),fun g => fail ((it_copy_iff r).mp g),bad,no⟩
  intro b nb be
  refine ⟨fun g => fail ((it_patch_iff r nb be).mp g),?_⟩
  rintro ⟨A,cover,step⟩
  exact no ((it_motion cell).2.2.mp (it_history r nb be A cover step))

#print axioms it_closed
#print axioms it_gap_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
