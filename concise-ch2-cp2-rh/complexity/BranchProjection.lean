import BranchWitness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}

/-- Replacing the terminal by an agreeing table preserves the whole
    return, including the action at the original unit. -/
theorem branch_change (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ d R U V, level d R U → equal U V → level d R V := by
  intro equal move stage level d R U V
  rintro ⟨r,x,ex,u,a,ea,ax⟩ eq
  exact ⟨r,x,ex,views_congr u eq,a,fun j => (eq e j).symm.trans (ea j),ax⟩

/-- The unit table is itself a return over the unit at every count. -/
theorem branch_unit_return (w : rw_marked Q e o f M D P) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ d, rc_count Q e o d → level d Q Q := by
  intro move stage level d hd
  have unit : rpow_at Q e o e d e := by
    refine rc_induct hd (fun j => rpow_at Q e o e j e) ?_ ?_
    · exact fun _ z => rpow_move w (rpow_zero am_unit) am_refl (am_rev z) am_refl
    exact fun _ _ _ prev step => rpow_succ prev step am_one_left
  exact ⟨views_self Q,e,fun _ => Iff.rfl,views_self Q,e,fun _ => Iff.rfl,unit⟩

/-- Forget the last split by composing the terminal with itself. -/
theorem branch_project (w : rw_marked Q e o f M D P) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R U, level m R U ↔ SameViews Q U ∧ level d R (ReadThrough Q U U) := by
  intro move stage level d m hd dd R U
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have fb := (branch_feedback w two).2.2 d m hd dd
  constructor
  · rintro ⟨r,x,ex,u⟩
    obtain ⟨v,sq⟩ := (fb x U).mp u
    exact ⟨v,r,x,ex,sq⟩
  rintro ⟨v,r,x,ex,sq⟩
  exact ⟨r,x,ex,(fb x U).mpr ⟨v,sq⟩⟩

/-- Two tables with the same views can be read in either order. -/
theorem branch_commute (w : rw_marked Q e o f M D P) (ee : Q e e)
    (u : SameViews Q U) (v : SameViews Q V) :
    ∀ i j, ReadThrough Q U V i j ↔ ReadThrough Q V U i j := by
  obtain ⟨a,ea,_⟩ := branch_scale w u
  obtain ⟨b,eb,_⟩ := branch_scale w v
  obtain ⟨c,ba,_⟩ := am_total w (branch_action w ee v eb).1 a
  have ab := aq_comm w ba (branch_action w ee u ea).1
  exact (branch_same_scale w (views_product w.1 u v) (views_product w.1 v u)
    (branch_product w v ea eb ba) (branch_product w u eb ea ab)).mpr am_refl

#print axioms branch_change
#print axioms branch_unit_return
#print axioms branch_project
#print axioms branch_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
