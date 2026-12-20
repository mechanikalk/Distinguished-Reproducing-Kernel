import BranchInquiryExact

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

/-- The whole level and the level with one parent
    omitted are definite on that level and stable on all tables. -/
theorem branch_inquiry_level (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    ∀ d R, binary d R (level d R) ∧ ∀ A, level d R A →
      binary d R (fun B => level d R B ∧ ¬ equal A B) := by
  intro equal move stage level stable binary
  intro d R
  have all : binary d R (level d R) :=
    ⟨fun A B eq => ⟨fun a => branch_change Q e o d R A B a eq,
      fun b => branch_change Q e o d R B A b (fun i j => (eq i j).symm)⟩,fun _ a => .inl a⟩
  refine ⟨all,?_⟩
  intro A a
  have no := branch_negate Q e o d R _ (branch_table_test w ee d R A a)
  constructor
  · intro B U eq
    exact ⟨fun p => ⟨(all.1 B U eq).mp p.1,(no.1 B U eq).mp p.2⟩,
      fun p => ⟨(all.1 B U eq).mpr p.1,(no.1 B U eq).mpr p.2⟩⟩
  intro B b
  rcases no.2 B b with yes|miss
  · exact .inl ⟨b,yes⟩
  exact .inr (fun p => miss p.2)

#print axioms branch_inquiry_level
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
