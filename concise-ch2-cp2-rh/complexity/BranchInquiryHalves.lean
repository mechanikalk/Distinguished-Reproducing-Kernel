import BranchInquiryFilter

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

/-- Decidability of part membership descends to each
    child in the recovered split, including outside the part. -/
theorem branch_inquiry_halves (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    ∀ d R l A k S T, binary d R (level l A) →
      (∀ U, (level l A U ↔ level k S U ∨ level k T U) ∧
        (level k S U → ¬ level k T U)) →
      binary d R (level k S) ∧ binary d R (level k T) := by
  intro equal move stage level stable binary
  intro d R l A k S T b split
  have classify (U : X → X → Prop) (u : level d R U) :
      (level k S U ∨ ¬ level k S U) ∧ (level k T U ∨ ¬ level k T U) := by
    rcases b.2 U u with yes|no
    · rcases (split U).1.mp yes with s|t
      · exact ⟨.inl s,.inr ((split U).2 s)⟩
      exact ⟨.inr (fun s => (split U).2 s t),.inl t⟩
    exact ⟨.inr (fun s => no ((split U).1.mpr (.inl s))),
      .inr (fun t => no ((split U).1.mpr (.inr t)))⟩
  exact ⟨⟨(branch_inquiry_level w ee k S).1.1,fun U u => (classify U u).1⟩,
    ⟨(branch_inquiry_level w ee k T).1.1,fun U u => (classify U u).2⟩⟩

#print axioms branch_inquiry_halves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
