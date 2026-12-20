import BranchSpanCompare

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

/-- Restrict legal answers to the inputs giving one specified reading.
    A hit remains exactly when the reading matches and an original hit
    exists. Agreement of inputs preserves both conditions. -/
theorem branch_span_mask (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let restricted := fun (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y : (((X → X → Prop) → Prop) → X → X → Prop)) A F U =>
      equal A (Y F) ∧ V F U
    ∀ d R m S V, legal d R m S V →
      ∀ b Y, fits d R b Y → visible d R Y → ∀ A, level b Q A →
        legal d R m S (restricted V Y A) ∧
        ∀ F, binary d R F →
          (finds m S (restricted V Y A F) ↔ equal A (Y F) ∧ finds m S (V F)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds fits visible restricted
  intro d R m S V law b Y bound see A a
  have test := branch_table_test w ee b Q A a
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro F f
    have ok := law.1 F f
    constructor
    · intro U T u eq
      have same := ok.1 U T u eq
      exact ⟨fun p => ⟨p.1,same.mp p.2⟩,fun p => ⟨p.1,same.mpr p.2⟩⟩
    intro U u
    rcases test.2 (Y F) (bound F f) with yes|no
    · rcases ok.2 U u with hit|miss
      · exact .inl ⟨yes,hit⟩
      exact .inr (fun p => miss p.2)
    exact .inr (fun p => no p.1)
  · intro F G f g agree U u
    have bit := test.1 (Y F) (Y G) (see F G f g agree)
    have hit := law.2 F G f g agree U u
    exact ⟨fun p => ⟨bit.mp p.1,hit.mp p.2⟩,fun p => ⟨bit.mpr p.1,hit.mpr p.2⟩⟩
  intro F _
  constructor
  · rintro ⟨U,u,eq,hit⟩
    exact ⟨eq,U,u,hit⟩
  rintro ⟨eq,U,u,hit⟩
  exact ⟨U,u,eq,hit⟩

#print axioms branch_span_mask
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
