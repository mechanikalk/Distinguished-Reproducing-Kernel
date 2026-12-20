import BranchRateCorners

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

/-- Both tests for an answer on one side, and their union,
    are definite and respect agreement of candidates. -/
theorem branch_rate_sides (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let localAt := fun d R (B : (((X → X → Prop) → Prop) → Prop)) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
    let singleAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ U, level m S U → ∃ A, level d R A ∧ localAt d R (fun F => V F U) A
    let upAt := fun d R m S
        (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
      level m S U ∧ ∀ F, binary d R F → F A → V F U
    let downAt := fun d R m S
        (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
      level m S U ∧ ∀ F, binary d R F → ¬ F A → V F U
    let side := fun d R m S V A U => upAt d R m S V A U ∨ downAt d R m S V A U
    ∀ d R m S V, legal d R m S V → singleAt d R m S V → ∀ A, level d R A →
      binary m S (upAt d R m S V A) ∧ binary m S (downAt d R m S V A) ∧
        binary m S (side d R m S V A) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal localAt
  intro singleAt upAt downAt side
  intro d R m S V ok one A a
  have on : binary d R (fun _ => Q e e) :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
  have tag := branch_table_test w ee d R A a
  have cut := branch_rate_corners w ee d R m S V one A a
  have test (U : X → X → Prop) (u : level m S U) (F G : (X → X → Prop) → Prop)
      (f : binary d R F) (g : binary d R G) (P : Prop) (pin : P ↔ V F U ∧ V G U) :
      P ∨ ¬ P := by
    rcases (ok.1 F f).2 U u with y|n
    · rcases (ok.1 G g).2 U u with z|m
      · exact .inl (pin.mpr ⟨y,z⟩)
      exact .inr (fun p => m (pin.mp p).2)
    exact .inr (fun p => n (pin.mp p).1)
  have keep (U B : X → X → Prop) (eq : equal U B) (u : level m S U)
      (F : (X → X → Prop) → Prop) (f : binary d R F) := ((ok.1 F f).1 U B u eq).mp
  have hi : binary m S (upAt d R m S V A) := by
    constructor
    · intro U B eq
      exact ⟨fun p => ⟨branch_change Q e o m S U B p.1 eq,
          fun F f y => keep U B eq p.1 F f (p.2 F f y)⟩,
        fun p => ⟨branch_change Q e o m S B U p.1 (fun i j => (eq i j).symm),
          fun F f y => keep B U (fun i j => (eq i j).symm) p.1 F f (p.2 F f y)⟩⟩
    exact fun U u => test U u _ _ on tag _ (cut U u).1
  have lo : binary m S (downAt d R m S V A) := by
    constructor
    · intro U B eq
      exact ⟨fun p => ⟨branch_change Q e o m S U B p.1 eq,
          fun F f y => keep U B eq p.1 F f (p.2 F f y)⟩,
        fun p => ⟨branch_change Q e o m S B U p.1 (fun i j => (eq i j).symm),
          fun F f y => keep B U (fun i j => (eq i j).symm) p.1 F f (p.2 F f y)⟩⟩
    exact fun U u => test U u _ _ (branch_negate Q e o d R _ on)
      (branch_negate Q e o d R _ tag) _ (cut U u).2
  refine ⟨hi,lo,?_,?_⟩
  · intro U B eq
    constructor
    · rintro (p|p)
      · exact .inl ((hi.1 U B eq).mp p)
      exact .inr ((lo.1 U B eq).mp p)
    rintro (p|p)
    · exact .inl ((hi.1 U B eq).mpr p)
    exact .inr ((lo.1 U B eq).mpr p)
  intro U u
  rcases hi.2 U u with y|n
  · exact .inl (.inl y)
  rcases lo.2 U u with z|m
  · exact .inl (.inr z)
  right
  rintro (p|p)
  · exact n p
  exact m p

#print axioms branch_rate_sides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
