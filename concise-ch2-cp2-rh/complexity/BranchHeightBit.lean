import BranchHeightBalance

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

/-- Represent a definite question by the two existing
    children at the first split. Every input has an answer and
    every correct answer determines the requested bit. -/
theorem branch_height_bit (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let tagTask := fun (U Z : X → X → Prop)
        (B : (((X → X → Prop) → Prop) → Prop)) F A =>
      (B F ∧ equal U A) ∨ (¬ B F ∧ equal Z A)
    ∀ t U Z, level t Q U → level t Q Z → ¬ equal U Z →
      ∀ d R B, clear d R B →
        legal d R t Q (tagTask U Z B) ∧
        ∀ F, binary d R F → finds t Q (tagTask U Z B F) ∧
          ∀ A, tagTask U Z B F A → (B F ↔ equal U A) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro clear tagTask
  intro t U Z u z distinct d R B test
  have moveTag (A T D : X → X → Prop) (eq : equal A T) :
      equal D A ↔ equal D T :=
    ⟨fun a x y => (a x y).trans (eq x y),fun b x y => (b x y).trans (eq x y).symm⟩
  constructor
  · constructor
    · intro F f
      constructor
      · intro A T _ eq
        constructor
        · rintro (⟨yes,a⟩|⟨no,b⟩)
          · exact .inl ⟨yes,(moveTag A T U eq).mp a⟩
          exact .inr ⟨no,(moveTag A T Z eq).mp b⟩
        rintro (⟨yes,a⟩|⟨no,b⟩)
        · exact .inl ⟨yes,(moveTag A T U eq).mpr a⟩
        exact .inr ⟨no,(moveTag A T Z eq).mpr b⟩
      intro A a
      rcases test.1 F f with yes|no
      · rcases (branch_table_test w ee t Q U u).2 A a with eq|ne
        · exact .inl (.inl ⟨yes,eq⟩)
        exact .inr (fun p => ne (p.resolve_right (fun q => q.1 yes)).2)
      rcases (branch_table_test w ee t Q Z z).2 A a with eq|ne
      · exact .inl (.inr ⟨no,eq⟩)
      exact .inr (fun p => ne (p.resolve_left (fun q => no q.1)).2)
    intro F G f g same A _
    have eq := test.2 F G f g same
    constructor
    · rintro (⟨yes,a⟩|⟨no,b⟩)
      · exact .inl ⟨eq.mp yes,a⟩
      exact .inr ⟨fun y => no (eq.mpr y),b⟩
    rintro (⟨yes,a⟩|⟨no,b⟩)
    · exact .inl ⟨eq.mpr yes,a⟩
    exact .inr ⟨fun y => no (eq.mp y),b⟩
  intro F f
  constructor
  · rcases test.1 F f with yes|no
    · exact ⟨U,u,.inl ⟨yes,fun _ _ => Iff.rfl⟩⟩
    exact ⟨Z,z,.inr ⟨no,fun _ _ => Iff.rfl⟩⟩
  rintro A (⟨yes,a⟩|⟨no,b⟩)
  · exact ⟨fun _ => a,fun _ => yes⟩
  exact ⟨fun y => (no y).elim,fun a => (distinct (fun x j => (a x j).trans (b x j).symm)).elim⟩

#print axioms branch_height_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
