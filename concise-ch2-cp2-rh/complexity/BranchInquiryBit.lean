import BranchInquiryMiddle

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

/-- The unit entry reports success or failure. It is
    positive on every singleton and negative on the empty input. -/
theorem branch_inquiry_bit (Q : X → X → Prop) (e o : X) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let returnBit := fun d R F (T : X → X → Prop) => T e e ↔ finds d R F
    let answersAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∀ A, level d R A → ∃ T, ∀ F, C F → F A → agreeable L F T
    let misses := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∃ T, ∀ F, C F → ¬ finds d R F → agreeable L F T
    let apartOff := fun d R L =>
      ∀ A, level d R A → ∀ T, agreeable L off T → ¬ agreeable L (point A) T
    ∀ d R C, answersAt d R C (returnBit d R) ∧ misses d R C (returnBit d R) ∧
      apartOff d R (returnBit d R) := by
  intro equal move stage level finds off point agreeable returnBit answersAt
  intro misses apartOff
  intro d R C
  refine ⟨?_,⟨fun _ _ => ¬ Q e e,?_⟩,?_⟩
  · intro A a
    exact ⟨Q,fun _ _ hit _ eq => ⟨fun _ => ⟨A,a,hit⟩,fun _ => (eq e e).mp ee⟩⟩
  · intro F _ no T eq
    exact ⟨fun p => ((eq e e).mpr p ee).elim,fun p => (no p).elim⟩
  intro A a T zero one
  have hit := (one T (fun _ _ => Iff.rfl)).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
  obtain ⟨_,_,no⟩ := (zero T (fun _ _ => Iff.rfl)).mp hit
  exact no ee

#print axioms branch_inquiry_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
