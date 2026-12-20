import BranchMatchShift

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

/-- A live factor acting on the left preserves a table
    which distinguishes only origins and nonorigins. -/
theorem branch_match_transport (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let sameKind := fun i j => Origin Q i ↔ Origin Q j
    let flat := fun S : X → X → Prop =>
      (∀ i j k l, sameKind i k → sameKind j l → (S i j ↔ S k l)) ∧ ∀ i j, S i j ∨ ¬ S i j
    ∀ A B, SameViews Q A → flat B → equal (ReadThrough Q A B) B := by
  intro equal sameKind flat
  intro A B a b i j
  constructor
  · rintro ⟨k,row,hit⟩
    exact (b.1 i j k j (branch_match_kind w A a i k row) Iff.rfl).mpr hit
  intro hit
  obtain ⟨k,row⟩ := views_row (views_reverse a) i
  exact ⟨k,row,(b.1 i j k j (branch_match_kind w A a i k row) Iff.rfl).mp hit⟩

#print axioms branch_match_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
