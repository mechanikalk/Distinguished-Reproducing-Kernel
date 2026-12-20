import BranchPoolFlip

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

/-- In each surviving uncollapsed form, a right
    contact certifies that the middle row is live. -/
theorem branch_pool_row (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let poolImage := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∃ lift, (∀ A, level d R A → SameViews Q (lift A)) ∧
        (∀ A B, level d R A → level d R B → equal (lift A) (lift B) → equal A B) ∧
        ∀ F, equal (W F) (stream d R lift F)) ∧
      ∀ i j, ∃ x y, ∀ F, W F i j ↔ raw d R F x y
    let fixedLive := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
      ∃ S, SameViews Q S ∧ ∀ F, equal (W F) S
    let rightRow := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
      ∀ F i j, W F i j → ∃ k, Q i k
    ∀ d R W, fixedLive W ∨ poolImage d R W → rightRow W := by
  intro equal move stage level stream raw poolImage fixedLive rightRow
  intro d R W shape F i j hit
  have contact (A : X → X → Prop) (a : SameViews Q A) (h : A i j) : ∃ k, Q i k := by
    obtain ⟨k,col⟩ := views_row (views_reverse (views_transpose a)) j
    exact ⟨k,(col i).mp h⟩
  rcases shape with ⟨S,s,eq⟩|⟨⟨lift,live,_,image⟩,_⟩
  · exact contact S s ((eq F i j).mp hit)
  obtain ⟨A,a,_,p⟩ := (image F i j).mp hit
  exact contact _ (live A a) p

#print axioms branch_pool_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
