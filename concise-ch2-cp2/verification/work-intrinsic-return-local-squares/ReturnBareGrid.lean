import ReturnBarePeriod
import ReturnBareTurnFull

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
/-- One repeated motion H and one intermediate point i per target.
    The special incoming case closes by two more steps of H. -/
def ls_grid (Q : X → X → Prop) (e o : X) (M D : X → X → Prop) :=
  DistinctAxis Q e ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      D e u ∧ D i v ∧ H u v ∧
      (M a o → Chain H H a e) ∧ ls_repeat Q e o i H

theorem ls_axis (w : ls_grid Q e o M D) : wa_axis Q e o D := by
  refine ⟨w.1,?_⟩
  intro a ra
  rcases w.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv⟩

theorem ls_tests (w : ls_grid Q e o M D) : ls_cycle Q e o := by
  intro a ra
  rcases w.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,_,_,_,_,rep⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,p,ei,ia,rep⟩

theorem ls_recur (base : cpx_base Q e o M) (w : ls_grid Q e o M D) : rg_recur Q M := by
  obtain ⟨_,step,_⟩ := pmx_restore base
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨rk,ne⟩ := ls_incoming base ko
  obtain ⟨H,J,i,_,_,p,ei,ik,_,_,_,close,_⟩ := (w.2 k rk).resolve_left ne
  exact (ls_period_iff base ko p ei ik).mpr (close ko)

theorem ls_grid_of (fr : sgl_frame Q e o M) (ok : Concise.ContactInput.datum Q)
    (d : Bridge Q Q D) (turn : sgl_row Q e D) : ls_grid Q e o M D := by
  obtain ⟨base,rec⟩ := ent_marked.mp (sgl_exact.mp fr)
  have r := wa_forward (wa_distinct fr) d (wt_required fr.2.2.2.1 d turn)
  refine ⟨r.1,?_⟩
  intro a ra
  rcases r.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,
    fun ao => (ls_period_iff base ao p ei ia).mp rec,ls_repeat_of_datum base ok p ei⟩

theorem ls_step (base : cpx_base Q e o M) (rec : rg_recur Q M)
    (split : ws_step Q e f M) : sgl_step Q e f M := by
  obtain ⟨_,step,_⟩ := pmx_restore base
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨rk,ne⟩ := ls_incoming base ko
  obtain ⟨zero,_,axis,_⟩ := ent_facts base
  have ke := (step.2.2 _ _ ko).resolve_right (fun ⟨t,_,ot⟩ => zero t ot)
  intro x u xu
  rcases split x u xu with hit|⟨xe,rx|rest⟩
  · exact .inl hit
  · have row : SameRow Q k x := sgl_project (sgl_required base) ke xe rk rx
    have eq := ((axis k rk).resolve_left ne).2 x row
    exact .inr ⟨xe,.inl ⟨rx,eq.symm ▸ (sgl_calibrate base).mp rec k ko⟩⟩
  exact .inr ⟨xe,.inr rest⟩

#print axioms ls_grid
#print axioms ls_axis
#print axioms ls_tests
#print axioms ls_recur
#print axioms ls_grid_of
#print axioms ls_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
