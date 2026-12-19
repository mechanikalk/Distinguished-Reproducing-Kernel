import BranchProjection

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

/-- A transition preserves the given parent exactly when it returns
    to the unit table. It can therefore be reused at any parent. -/
theorem branch_displacement (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    ∀ d R U V A, level d R U → edge U V A → (level d R V ↔ level d Q A) := by
  intro equal move stage level edge d R U V A h b
  constructor
  · intro k
    obtain ⟨r,x,ex,u,a,ea,ax⟩ := h
    obtain ⟨_,y,ey,v,c,ec,cy⟩ := k
    obtain ⟨s,ab⟩ := b
    obtain ⟨l,el,_⟩ := branch_scale w s
    obtain ⟨p,la,_⟩ := am_total w (branch_action w ee s el).1 a
    have pc := (branch_same_scale w (views_product w.1 u s) v (branch_product w s ea el la) ec).mp ab
    have px := rpow_move w cy (am_rev pc) am_refl (fun i => (ey i).symm.trans (ex i))
    obtain ⟨z,hz,lz,_⟩ := rpow_total w (branch_action w ee s el).1 (rpow_count ax)
    have zx := (rpow_product w la lz ax).mp px
    have live := branch_action w ee r ex
    have ze := (am_cancel w live.2.1 (aq_comm w zx live.1) (am_one_right w live.1)).mpr am_refl
    exact ⟨views_self Q,e,fun _ => Iff.rfl,s,l,el,rpow_move w lz am_refl am_refl ze⟩
  intro k
  have z := (branch_terminal_product w ee d R Q U A h k R).mpr (views_right_unit h.1)
  exact branch_change Q e o d R _ V z b.2

/-- All terminals over a fixed parent are connected by unique
    transitions returning to the unit, up to entrywise agreement. -/
theorem branch_transitive (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    ∀ d R U V, level d R U → level d R V →
      ∃ A, level d Q A ∧ edge U V A ∧ ∀ B, edge U V B ↔ equal A B := by
  intro equal move stage level edge d R U V u v
  have live {T : X → X → Prop} (h : level d R T) : SameViews Q T := by
    obtain ⟨_,_,_,s,_⟩ := h
    exact s
  obtain ⟨A,a,one⟩ := (branch_edge w ee).1 U V (live u) (live v)
  exact ⟨A,(branch_displacement w ee d R U V A u a).mp v,a,one⟩

#print axioms branch_displacement
#print axioms branch_transitive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
