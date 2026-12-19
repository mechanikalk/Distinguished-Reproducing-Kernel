import BranchSlotParent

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

/-- Read acceptance at each address of a fixed listing. Agreement
    of addresses suffices and existence is preserved in both directions. -/
theorem branch_slot_read (Q : X → X → Prop) (e o : X) :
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
    let regular := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → binary m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    ∀ d R m S V, legal d R m S V → ∀ b H, listing d R m S V b H →
      regular d R b Q (atSlot b V H) ∧
      ∀ F, binary d R F → (finds b Q (atSlot b V H F) ↔ finds m S (V F)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds coherent listing
  intro atSlot regular
  intro d R m S V legalV b H
  rintro ⟨keep,fit,cover⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro F f
    constructor
    · intro A B ab
      have ba : equal B A := fun i j => (ab i j).symm
      exact ⟨fun h => ⟨branch_change Q e o b Q _ _ h.1 ab,
        ((legalV.1 F f).1 _ _ (fit A h.1) (keep _ _ ab)).mp h.2⟩,
        fun h => ⟨branch_change Q e o b Q _ _ h.1 ba,
          ((legalV.1 F f).1 _ _ (fit B h.1) (keep _ _ ba)).mp h.2⟩⟩
    intro A a
    rcases (legalV.1 F f).2 _ (fit A a) with y|n
    · exact .inl ⟨a,y⟩
    exact .inr (fun z => n z.2)
  · intro F G f g eq A a
    have law := legalV.2 F G f g eq _ (fit A a)
    exact ⟨fun z => ⟨a,law.mp z.2⟩,fun z => ⟨a,law.mpr z.2⟩⟩
  intro F f
  constructor
  · rintro ⟨A,a,_,hit⟩
    exact ⟨H A,fit A a,hit⟩
  intro yes
  obtain ⟨A,a,hit⟩ := cover F f yes
  exact ⟨A,a,a,hit⟩

#print axioms branch_slot_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
