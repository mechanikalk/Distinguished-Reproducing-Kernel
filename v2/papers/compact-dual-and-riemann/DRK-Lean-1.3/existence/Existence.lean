import Model
import RecordReturn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

/-- Existence with the test, the projections and the recording rule
    proved and recorded for this example. -/
theorem polar_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (C B : X → X → X → Prop),
    Q e e ∧ rax_solution Q e C B ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) ∧
    (∀ e, Q e e →
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y, ∃ z, value x y z ∧ ∀ w, value x y w → Contact.Row Q z w) ∧
    (∀ x, ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x)) ∧
    (∀ x, ∃ z, Contact.A Q e z ∧ Contact.Agree Q e x z) ∧
    (∀ x y, (∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x)) ∧
    ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨X,Q,h⟩ := pencil_exists
  obtain ⟨⟨e,ee⟩,all⟩ := polar_select (polar_local_iff.mpr h)
  obtain ⟨sol,_,_,_,_,_,saved⟩ := all e ee
  exact ⟨X,Q,e,_,_,ee,sol,saved⟩

/-- The first pair of distinct feedback outputs on an actual solution. -/
theorem thermal_feedback_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o d a b : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      K e e d ∧ K d e a ∧ K d d b ∧ ¬ SameRow Q a b := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,solution,_,_,_,_,_,stages⟩ :=
    (thermal_feedback_from_datum (polar_recover sol ee)).2 e ee
  have start : PairedAfter Q e o K L o (SameRow Q e) := fun _ base _ => base o am_refl
  obtain ⟨_,x,_,d,_,peak,xd,_,_,_,_,_,_,a,b,_,da,_,_,db,_,_,_,_,_,sep⟩ :=
    stages o _ start
  obtain ⟨_,_,_,_,_,w,kc,_⟩ := au_criterion.mp (rax_solution_iff.mp solution)
  have ed := (kc e e d).mpr ((ac_move w (am_rev peak.1) (am_rev peak.1) am_refl).1
    ((kc x x d).mp xd))
  exact ⟨X,Q,e,o,d,a,b,K,L,ee,zero,solution,ed,da,db,(sep a da).2.1⟩

/-- The readback has a closed instance. -/
theorem thermal_rebuild_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      let T := thermal_rebuild_trace (PairedOutputs Q e o K L) (ReachedRows Q e o K L)
      let R := ContactLevel (thermal_rebuild_contact T)
      Equivalent Q R ∧
      (∀ x y z, K x y z ↔ ∃ i, (∀ a, T a a i) ∧ PathCompact R i x y z) ∧
      (∀ x y z, L x y z ↔ ∃ i, (∀ a, T a a i) ∧ PathPartner R i x y z) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,⟨_,_,_,_,_,_,_,same,k,l,_⟩,_⟩ :=
    (thermal_rebuild_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,same,k,l⟩

/-- Apply the recovery theorem to the example constructed by polar_closed. -/
theorem sight_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ SightLaws Q e o K L ∧
        hs_member K L (SightLaws Q e o K L) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,s,laws,record⟩ := (sight_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,origin,s,laws,record⟩

/-- The strict change in the answer to the very same partner reading
    occurs in the closed model. -/
theorem thermal_sight_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (a b h k l : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      let F := PairedOutputs Q e o K L
      let V := F (SameRow Q e)
      let W := F V
      ¬ SameRow Q a b ∧ K a e k ∧ L a e l ∧ SameCell K L a e b e ∧
      K e e h ∧ ¬ SameCell K L a h b h ∧
      V h ∧ ¬ V k ∧ W k ∧ (∀ z, F (SameRow Q h) z ↔ F (SameRow Q k) z) ∧
      K k l h ∧ L k l o ∧
      ¬ (∃ x, V x ∧ LabelMate K L e x l) ∧ ∃ x, W x ∧ LabelMate K L e x l := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,proof,_⟩ := (thermal_sight_from_datum (polar_recover sol ee)).2 e ee
  -- Keep the same witnesses throughout. The first three conjuncts are
  -- the observation laws, order and symmetry, followed by the exception.
  obtain ⟨_,_,_,exception⟩ := proof
  obtain ⟨a,b,k,l,h,_,_,_,_,ne,_,_,_,_,_,_,_,_,reports⟩ := exception
  obtain ⟨ak,al,one,_,eh,split,_,_,stages⟩ := reports
  obtain ⟨_,_,vh,gap,wk,_,_,_,_,_,none,yes,_,feedback⟩ := stages
  obtain ⟨_,back,pole,_,_,_,_,_,_,single,_⟩ := feedback
  exact ⟨X,Q,e,o,K,L,a,b,h,k,l,ee,zero,tables,ne,ak,al,one,eh,split,
    vh,gap,wk,single,back,pole,none,yes⟩

/-- The first occurrence is realized in the closed model as well. -/
theorem thermal_three_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      let F := PairedOutputs Q e o K L
      let U₀ := SameRow Q e
      ∀ z, Origin Q z → ¬ U₀ z ∧ ¬ F U₀ z ∧ ¬ F (F U₀) z ∧ F (F (F U₀)) z := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,result,_⟩ := (thermal_three_from_datum (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,_,_,_,_,_,_,_,stages⟩ := result
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,blank,_⟩ := stages
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,blank⟩

/-- The closed model realizes the same obstruction. -/
theorem thermal_trace_one_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ TraceOneObstruction Q e o K L := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,loss,_⟩ :=
    (thermal_trace_one_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,loss⟩

theorem thermal_trace_blank_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ TraceBlankCut Q e o K L := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,cut,_⟩ :=
    (thermal_trace_blank_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,cut⟩

theorem trace_stages_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ TraceStageFacts Q e o K L := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,out,_⟩ :=
    (trace_stages_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,out⟩

theorem record_return_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ RecordLaws Q e o K L := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,s,h,_⟩ :=
    (record_return_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,s,h⟩

#print axioms polar_closed
#print axioms thermal_feedback_witness
#print axioms thermal_rebuild_witness
#print axioms sight_model
#print axioms thermal_sight_witness
#print axioms thermal_three_witness
#print axioms thermal_trace_one_witness
#print axioms thermal_trace_blank_witness
#print axioms trace_stages_witness
#print axioms record_return_witness

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
