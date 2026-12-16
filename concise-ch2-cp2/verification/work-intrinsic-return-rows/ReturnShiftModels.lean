import ReturnShiftMetric
import ReturnShiftSelection
import ReturnCutModels
import ReturnShiftRun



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


variable {L A B : X → X → X → Prop}


/-- An explicit existence theorem with no supplied geometry. The same
    point set supports the full and the compressed cycles. -/
theorem sh_model :
    ∃ (X : Type) (K L A B : X → X → X → Prop) (e f o : X),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧
      Partners K L e f o ∧ ir_datum (Links K) ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table K) L ∧ Agree (sh_table L) K ∧ ¬ Agree K L ∧
      Equivalent (Links A) (Links K) ∧ Equivalent (Links B) (Links L) ∧
      Agree (sh_table A) B ∧ Agree (sh_table B) A ∧ ¬ Agree A B ∧
      (∀ x y, ∃ z, A x y z ∧ ∀ t, A x y t → t=z) ∧
      (∀ x y, ∃ z, B x y z ∧ ∀ t, B x y t → t=z) ∧
      Agree (ReadQ A) (ReadQ K) ∧ Agree (ReadS A) (ReadS K) ∧
      Agree (ReadQ B) (ReadQ K) ∧ Agree (ReadS B) (ReadS K) ∧
      ¬ WholeComparison A ∧ ¬ WholeComparison B := by
  obtain ⟨X,K,L,e,f,o,num,g,un,full,_⟩ := kc_full_model
  have du := kc_trial_iff.mp g
  obtain ⟨kl,lk,_,_,ne,_⟩ := sh_cycle du
  obtain ⟨ak,bl,_,_,ab,ba,diff,_,na,nb⟩ := sh_counter du
  obtain ⟨_,_,ta,tb⟩ := sh_bin_steps du
  obtain ⟨aq,as',bq,bs⟩ := sh_all_metric du
  exact ⟨X,K,L,_,_,e,f,o,num,du,full,un,kl,lk,ne,ak,bl,ab,ba,diff,ta,tb,aq,as',bq,bs,na,nb⟩

/-- Even genuine whole comparison, with the derived partner, a uniform
    unit and fresh simultaneous refinements, leaves the endpoint open. -/
theorem sh_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      WholeComparison K ∧ Partners K (sh_table K) e f o ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table (sh_table K)) K ∧ ¬ Agree K (sh_table K) ∧
      kc_fresh K e f o ∧ (¬ ∃ h, kc_cut K e f o e h) ∧ ¬ ir_datum (Links K) := by
  obtain ⟨X,K,_,e,f,o,r,_,un,_,fresh,fail,bad⟩ := kc_gap_model
  exact ⟨X,K,e,f,o,datum_full r.datum,sh_partner r,un,(sh_involution r).1,
    (sh_involution r).2,fresh,fail,bad⟩

/-- The competing evaluations exist at all finite depths. Every
    spread at equal arguments reads as exactly the original unit. -/
theorem sh_evaluation :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X)
      (F : Nat → X → X → X → Prop),
      ReturnsAt K e f o ∧ ir_datum (Links K) ∧
      (∃ t, K e e t ∧ ¬ F 0 e e t ∧ F 0 e e e ∧ ¬ K e e e) ∧
      ∀ n : Nat, Agree (F n.succ) (sh_table (F n)) ∧
        Agree (F n.succ.succ) (F n) ∧ ¬ Agree (F n.succ) (F n) ∧
        Agree (ReadQ (F n)) (ReadQ K) ∧ Agree (ReadS (F n)) (ReadS K) ∧
        (∀ x z, ReadS (F n) x x z ↔ z=e) ∧ ¬ WholeComparison (F n) := by
  obtain ⟨X,K,L,e,f,o,_,g,_,full,_⟩ := kc_full_model
  have du := kc_trial_iff.mp g
  have r := datum_returns_at du.1
  let F : Nat → X → X → X → Prop :=
    Nat.rec (motive:=fun _ => X → X → X → Prop) (sh_bin K e o) (fun _ A => sh_table A)
  have step (n : Nat) : Agree (F n.succ) (sh_table (F n)) := fun _ _ _ => Iff.rfl
  exact ⟨X,K,e,f,o,F,r,full,sh_lost r,fun n =>
    ⟨step n,sh_bin_run du F (fun _ _ _ => Iff.rfl) step n⟩⟩

#print axioms sh_model
#print axioms sh_gap
#print axioms sh_evaluation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
