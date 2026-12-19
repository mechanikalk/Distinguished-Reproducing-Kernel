import BranchSlotCompose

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

/-- In a fixed listing each supplied candidate is known from its
    address. The corresponding acceptance test is still local. -/
theorem branch_slot_place (Q : X → X → Prop) (e o : X) :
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
    let atSlot := fun b (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (H : (X → X → Prop) → X → X → Prop) (F : ((X → X → Prop) → Prop)) A =>
      level b Q A ∧ V F (H A)
    let localAt := fun d R (B : (((X → X → Prop) → Prop) → Prop)) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
    let singleAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ U, level m S U → ∃ A, level d R A ∧ localAt d R (fun F => V F U) A
    let parentTests := fun d R b (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → binary b Q (g F)) ∧
      ∀ T, level b Q T → ∃ A, level d R A ∧ localAt d R (fun F => g F T) A
    ∀ d R m S V, legal d R m S V → singleAt d R m S V →
      ∀ b H, listing d R m S V b H → parentTests d R b (atSlot b V H) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds coherent listing
  intro atSlot localAt singleAt parentTests
  intro d R m S V ok one b H listed
  have test := (branch_slot_read Q e o d R m S V ok b H listed).1
  refine ⟨test.1,?_⟩
  intro T t
  obtain ⟨A,a,law⟩ := one _ (listed.2.1 T t)
  refine ⟨A,a,?_⟩
  intro F G f g eq
  have read := law F G f g eq
  exact ⟨fun h => ⟨t,read.mp h.2⟩,fun h => ⟨t,read.mpr h.2⟩⟩

#print axioms branch_slot_place
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
