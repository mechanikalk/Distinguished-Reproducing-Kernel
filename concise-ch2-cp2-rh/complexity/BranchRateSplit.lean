import BranchRateCompare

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

/-- One fixed selector finds a parent admitting answers on both
    sides, or certifies absence at every parent. No choice of checking
    paths is required to decide this alternative. -/
theorem branch_rate_split (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let doubleAt := fun d R m S V A =>
      level d R A ∧ finds m S (upAt d R m S V A) ∧ finds m S (downAt d R m S V A)
    ∀ d R, SameViews Q R → ∀ take, rule d take → ∀ m S, SameViews Q S →
      ∀ pick, rule m pick → ∀ V, legal d R m S V → singleAt d R m S V →
        binary d R (doubleAt d R m S V) ∧
        (doubleAt d R m S V (take R (doubleAt d R m S V)) ∨ ¬ finds d R (doubleAt d R m S V)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro rule localAt singleAt upAt downAt doubleAt
  intro d R r take use m S s pick select V ok one
  have test (H : (X → X → Prop) → Prop) (yes : binary m S H) :
      finds m S H ∨ ¬ finds m S H := by
    obtain ⟨u,law,_⟩ := select S H s yes
    rcases yes.2 _ u with p|n
    · exact .inl (law.mp p)
    exact .inr (fun h => n (law.mpr h))
  have dec : binary d R (doubleAt d R m S V) := by
    refine ⟨fun A B eq => (branch_rate_compare Q e o d R m S V A B eq).2.2.2,?_⟩
    intro A a
    obtain ⟨pos,neg,_⟩ := branch_rate_sides w ee d R m S V ok one A a
    rcases test _ pos with y|n
    · rcases test _ neg with z|no
      · exact .inl ⟨a,y,z⟩
      exact .inr (fun h => no h.2.2)
    exact .inr (fun h => n h.2.1)
  refine ⟨dec,?_⟩
  obtain ⟨a,law,_⟩ := use R _ r dec
  rcases dec.2 _ a with y|n
  · exact .inl y
  exact .inr (fun h => n (law.mpr h))

#print axioms branch_rate_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
