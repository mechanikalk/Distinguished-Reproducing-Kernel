import BranchRateSplit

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

/-- If no parent has answers on both sides, the same selector
    supplies one representative per parent. Every successful input is
    covered by these representatives. -/
theorem branch_rate_cover (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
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
    let doubleAt := fun d R m S V A =>
      level d R A ∧ finds m S (upAt d R m S V A) ∧ finds m S (downAt d R m S V A)
    let chosen := fun d R m S V
        (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) A =>
      pick S (side d R m S V A)
    ∀ d R m S, SameViews Q S → ∀ pick, rule m pick →
      ∀ V, legal d R m S V → singleAt d R m S V → ¬ finds d R (doubleAt d R m S V) →
      let H := chosen d R m S V pick
      (∀ A B, level d R A → level d R B → equal A B → equal (H A) (H B)) ∧
      (∀ A, level d R A → level m S (H A)) ∧
      ∀ F, binary d R F → finds m S (V F) → ∃ A, level d R A ∧ V F (H A) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro rule localAt singleAt upAt downAt side doubleAt chosen
  intro d R m S s pick select V ok one none H
  have use (A : X → X → Prop) (a : level d R A) :=
    select S _ s (branch_rate_sides w ee d R m S V ok one A a).2.2
  refine ⟨?_,fun A a => (use A a).1,?_⟩
  · intro A B a b eq
    exact (use A a).2.2 S _ (fun _ _ => Iff.rfl)
      (branch_rate_sides w ee d R m S V ok one B b).2.2
      (fun U _ => (branch_rate_compare Q e o d R m S V A B eq).2.2.1 U)
  rintro F f ⟨U,u,pass⟩
  obtain ⟨A,a,law⟩ := one U u
  have value := (use A a).2.1
  refine ⟨A,a,?_⟩
  rcases f.2 A a with y|n
  · have hi : upAt d R m S V A U :=
      ⟨u,fun G g hit => (law F G f g ⟨fun _ => hit,fun _ => y⟩).mp pass⟩
    rcases value.mpr ⟨U,u,.inl hi⟩ with p|p
    · exact p.2 F f y
    exact (none ⟨A,a,a,⟨U,u,hi⟩,_,p.1,p⟩).elim
  have lo : downAt d R m S V A U :=
    ⟨u,fun G g no => (law F G f g ⟨fun h => (n h).elim,fun h => (no h).elim⟩).mp pass⟩
  rcases value.mpr ⟨U,u,.inr lo⟩ with p|p
  · exact (none ⟨A,a,a,⟨_,p.1,p⟩,U,u,lo⟩).elim
  exact p.2 F f n

#print axioms branch_rate_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
