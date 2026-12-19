import BranchEdgeMeasure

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

/-- At any doubling depth every positive multiplicative reading agrees
    on two terminal tables exactly when it agrees on the inputs.
    Agreement also propagates to the entire transition. -/
theorem branch_edge_depth (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
      (∀ R, SameViews Q R → pos (F R)) ∧
      (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
      ∀ R S, SameViews Q R → SameViews Q S →
        equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    ∀ F, respects F → ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R S T U, level d R T → level d S U →
        (equal (F R) (F S) ↔ equal (F T) (F U)) ∧
        (equal (F R) Q ↔ equal (F T) Q) ∧
        (∀ A B, edge R T A → edge S U B → equal (F R) (F S) → equal (F A) (F B)) := by
  intro equal pos move respects stage level edge F law t n d two power
  have compare {A B C E : X → X → Prop} (h : level d A C) (k : level d B E) :
      equal (F A) (F B) ↔ equal (F C) (F E) := by
    have ac := branch_read_power w ee F law d A C h
    have be := branch_read_power w ee F law d B E k
    constructor
    · intro same
      obtain ⟨_,y,ey,s⟩ := be
      have ae : level d (F A) (F E) := ⟨ac.1,y,fun i => (same e i).trans (ey i),s⟩
      obtain ⟨_,_,_,c,_⟩ := h
      obtain ⟨_,_,_,b,_⟩ := k
      exact branch_positive_unique w ee t n d two power _ _ _ ac ae (law.1 C c) (law.1 E b)
    intro same
    obtain ⟨r,x,ex,c,a,ea,ax⟩ := ac
    obtain ⟨s,y,ey,b,l,el,ly⟩ := be
    have al := (branch_same_scale w c b ea el).mp same
    exact (branch_same_scale w r s ex ey).mpr (rpow_congr w ax ly al am_refl)
  intro R S T U h k
  have cmp := compare h k
  refine ⟨cmp,?_,?_⟩
  · have hd := (branch_power_cancel w two power).1
    have unit : rpow_at Q e o e d e := by
      refine rc_induct hd (fun j => rpow_at Q e o e j e) ?_ ?_
      · exact fun _ z => rpow_move w (rpow_zero am_unit) am_refl (am_rev z) am_refl
      exact fun _ _ _ prev step => rpow_succ prev step am_one_left
    have q : level d Q Q :=
      ⟨views_self Q,e,fun _ => Iff.rfl,views_self Q,e,fun _ => Iff.rfl,unit⟩
    have fq := branch_read_unit w ee F law
    have qu := compare h q
    exact ⟨fun v i j => (qu.mp (fun l m => (v l m).trans (fq l m).symm) i j).trans (fq i j),
      fun v i j => (qu.mpr (fun l m => (v l m).trans (fq l m).symm) i j).trans (fq i j)⟩
  intro A B a b same
  exact ((branch_edge_measure w ee F law).2.1 R T S U A B h.1 k.1 a b same).mp (cmp.mp same)

#print axioms branch_edge_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
