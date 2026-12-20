import BranchMatchSupport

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
variable {Y Z C E : X → X → Prop}

/-- Restricting a supplied mark to a contained level is
    a legal task. The recovered incidence determines membership. -/
theorem branch_match_half (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let portion := fun b S (F : (X → X → Prop) → Prop) U => level b S U ∧ F U
    ∀ d R b S, rc_count Q e o b → SameViews Q S →
      (∀ A, level b S A → level d R A) → legal d R d R (portion b S) ∧
      ∀ A, level d R A → level b S A ∨ ¬ level b S A := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal portion
  intro d R b S hb s inside
  have check (A : X → X → Prop) (a : level d R A) : level b S A ∨ ¬ level b S A := by
    obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee (branch_last Q e o d R A a)
    rcases branch_occurs w ee b hb S s e j with yes|no
    · obtain ⟨B,u,h⟩ := yes
      have eq := (pin e j hit B (branch_last Q e o b S B u)).mp h
      exact .inl (branch_change Q e o b S B A u (fun i k => (eq i k).symm))
    exact .inr (fun p => no ⟨A,p,hit⟩)
  refine ⟨⟨?_,?_⟩,check⟩
  · intro F f
    constructor
    · intro A B _ eq
      have keep := (branch_inquiry_level w ee b S).1.1 A B eq
      exact ⟨fun p => ⟨keep.mp p.1,(f.1 A B eq).mp p.2⟩,
        fun p => ⟨keep.mpr p.1,(f.1 A B eq).mpr p.2⟩⟩
    intro A a
    rcases check A a with yes|no
    · rcases f.2 A (inside A yes) with hit|miss
      · exact .inl ⟨yes,hit⟩
      exact .inr (fun p => miss p.2)
    exact .inr (fun p => no p.1)
  intro F G _ _ same A a
  exact ⟨fun p => ⟨p.1,(same A a).mp p.2⟩,fun p => ⟨p.1,(same A a).mpr p.2⟩⟩

#print axioms branch_match_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
