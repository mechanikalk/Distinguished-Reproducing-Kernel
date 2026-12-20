import BranchRateSides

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

/-- The two tests depend only on the parent up to table agreement. -/
theorem branch_rate_compare (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let upAt := fun d R m S
        (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
      level m S U ∧ ∀ F, binary d R F → F A → V F U
    let downAt := fun d R m S
        (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
      level m S U ∧ ∀ F, binary d R F → ¬ F A → V F U
    let side := fun d R m S V A U => upAt d R m S V A U ∨ downAt d R m S V A U
    let doubleAt := fun d R m S V A =>
      level d R A ∧ finds m S (upAt d R m S V A) ∧ finds m S (downAt d R m S V A)
    ∀ d R m S V A B, equal A B →
        (∀ U, upAt d R m S V A U ↔ upAt d R m S V B U) ∧
        (∀ U, downAt d R m S V A U ↔ downAt d R m S V B U) ∧
        (∀ U, side d R m S V A U ↔ side d R m S V B U) ∧
        (doubleAt d R m S V A ↔ doubleAt d R m S V B) := by
  intro equal move stage level stable binary finds upAt downAt side
  intro doubleAt
  intro d R m S V A B eq
  have pos : ∀ U, upAt d R m S V A U ↔ upAt d R m S V B U := fun _ =>
    ⟨fun p => ⟨p.1,fun F f y => p.2 F f ((f.1 A B eq).mpr y)⟩,
     fun p => ⟨p.1,fun F f y => p.2 F f ((f.1 A B eq).mp y)⟩⟩
  have neg : ∀ U, downAt d R m S V A U ↔ downAt d R m S V B U := fun _ =>
    ⟨fun p => ⟨p.1,fun F f y => p.2 F f (fun x => y ((f.1 A B eq).mp x))⟩,
     fun p => ⟨p.1,fun F f y => p.2 F f (fun x => y ((f.1 A B eq).mpr x))⟩⟩
  refine ⟨pos,neg,?_,?_⟩
  · intro U
    constructor
    · rintro (p|p)
      · exact .inl ((pos U).mp p)
      exact .inr ((neg U).mp p)
    rintro (p|p)
    · exact .inl ((pos U).mpr p)
    exact .inr ((neg U).mpr p)
  constructor
  · rintro ⟨a,⟨U,u,y⟩,T,t,n⟩
    exact ⟨branch_change Q e o d R A B a eq,⟨U,u,(pos U).mp y⟩,T,t,(neg T).mp n⟩
  rintro ⟨b,⟨U,u,y⟩,T,t,n⟩
  exact ⟨branch_change Q e o d R B A b (fun i j => (eq i j).symm),
    ⟨U,u,(pos U).mpr y⟩,T,t,(neg T).mpr n⟩

#print axioms branch_rate_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
