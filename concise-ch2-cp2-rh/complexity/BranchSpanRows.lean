import BranchSpanSlice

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

/-- A listing on each fiber of a record can be chosen so that
    agreeing record names have agreeing candidates at every slot. -/
theorem branch_span_rows (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let listing := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b H =>
      coherent H ∧ (∀ A, level b Q A → level m S (H A)) ∧
      ∀ F, binary d R F → finds m S (V F) → ∃ A, level b Q A ∧ V F (H A)
    let coversAt := fun d R m S V b => ∃ H, listing d R m S V b H
    let restricted := fun (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y : (((X → X → Prop) → Prop) → X → X → Prop)) A F U => equal A (Y F) ∧ V F U
    ∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
      ∀ d R m S V, legal d R m S V →
      ∀ (Y : (((X → X → Prop) → Prop) → X → X → Prop)) c,
        (∀ A, level b Q A → coversAt d R m S (restricted V Y A) c) →
        ∃ H : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
          (∀ A, level b Q A → listing d R m S (restricted V Y A) c (H A)) ∧
          ∀ A U, level b Q A → level b Q U → equal A U → ∀ T, equal (H A T) (H U T) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds coherent listing
  intro coversAt restricted t i b two size d R m S V law Y c cover
  have hb := (branch_power_cancel w two size).1
  have idx := branch_index_level w ee t i b two size Q (views_self Q)
  refine branch_span_select w b hb (level b Q) idx
    (fun A U a u => (branch_table_test w ee b Q A a).2 U u)
    (fun A H => listing d R m S (restricted V Y A) c H) cover ?_ ?_
  · rintro A U H _ _ au ⟨keep,live,hit⟩
    refine ⟨keep,live,?_⟩
    rintro F f ⟨B,v,uf,yes⟩
    have af : equal A (Y F) := fun x y => (au x y).trans (uf x y)
    obtain ⟨T,u,_,pass⟩ := hit F f ⟨B,v,af,yes⟩
    exact ⟨T,u,uf,pass⟩
  rintro A H J _ ⟨keep,live,hit⟩ same
  refine ⟨?_,fun T u => branch_change Q e o m S _ _ (live T u) (same T),?_⟩
  · intro T U tu x y
    exact (same T x y).symm.trans ((keep T U tu x y).trans (same U x y))
  intro F f yes
  obtain ⟨T,u,af,pass⟩ := hit F f yes
  exact ⟨T,u,af,((law.1 F f).1 _ _ (live T u) (same T)).mp pass⟩

#print axioms branch_span_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
