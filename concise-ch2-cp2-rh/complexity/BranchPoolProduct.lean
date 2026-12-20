import BranchPoolCollision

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

/-- The three forms are closed under products.
    This includes using the changing pool on both sides. -/
theorem branch_pool_product (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let poolImage := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∃ lift, (∀ A, level d R A → SameViews Q (lift A)) ∧
        (∀ A B, level d R A → level d R B → equal (lift A) (lift B) → equal A B) ∧
        ∀ F, equal (W F) (stream d R lift F)) ∧
      ∀ i j, ∃ x y, ∀ F, W F i j ↔ raw d R F x y
    let onlySingle := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F i j, W F i j → sparse d R F ∧ finds d R F
    let fixedLive := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
      ∃ S, SameViews Q S ∧ ∀ F, equal (W F) S
    let poolForm := fun d R W => fixedLive W ∨ poolImage d R W ∨ onlySingle d R W
    ∀ d R U V, poolForm d R U → poolForm d R V →
      poolForm d R (fun F => ReadThrough Q (U F) (V F)) := by
  intro equal move stage level finds stream sparse raw poolImage onlySingle
  intro fixedLive poolForm
  let rightRow := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
      ∀ F i j, W F i j → ∃ k, Q i k
  intro d R U V left right
  have finish (row : rightRow V) (test : poolImage d R U ∨ onlySingle d R U) :
      onlySingle d R (fun F => ReadThrough Q (U F) (V F)) := by
    rcases test with pool|one
    · exact branch_pool_collision w ee d R U V pool row
    rintro F i j ⟨z,read,x⟩
    obtain ⟨k,hit⟩ := row F z j x
    exact one F i k ((read k).mpr hit)
  rcases right with constant|pool|one
  · rcases left with ⟨S,s,eq⟩|other
    · obtain ⟨T,t,law⟩ := constant
      exact .inl ⟨_,views_product w.1 s t,fun F => branch_product_congr (eq F) (law F)⟩
    exact .inr (.inr (finish (branch_pool_row Q e o d R V (.inl constant)) other))
  · rcases left with known|other
    · exact .inr (.inl (branch_pool_shift w ee d R U V known pool))
    exact .inr (.inr (finish (branch_pool_row Q e o d R V (.inr pool)) other))
  refine .inr (.inr ?_)
  rintro F i j ⟨z,_,hit⟩
  exact one F z j hit

#print axioms branch_pool_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
