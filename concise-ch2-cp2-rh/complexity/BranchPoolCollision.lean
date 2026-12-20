import BranchPoolRow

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

/-- Any positive match with a transported pool on
    the left forces a single marked parent up to agreement. The
    right side needs only a live middle row. -/
theorem branch_pool_collision (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let rightRow := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
      ∀ F i j, W F i j → ∃ k, Q i k
    ∀ d R U V, poolImage d R U → rightRow V →
      onlySingle d R (fun F => ReadThrough Q (U F) (V F)) := by
  intro equal move stage level finds stream sparse raw poolImage onlySingle
  intro rightRow
  rintro d R U V ⟨⟨lift,live,faith,image⟩,_⟩ right F i j ⟨z,row,q⟩
  obtain ⟨k,hit⟩ := right F z j q
  obtain ⟨A,a,p,x⟩ := (image F i k).mp ((row k).mpr hit)
  have pin (B : X → X → Prop) (b : level d R B) (y : F B) : equal A B := by
    refine faith A B a b ?_
    exact branch_included_rows w ee _ _ (live A a) (live B b) i k x z
      (fun l h => (row l).mp ((image F i l).mpr ⟨A,a,p,h⟩))
      (fun l h => (row l).mp ((image F i l).mpr ⟨B,b,y,h⟩))
  exact ⟨fun B C b c u v l m => (pin B b u l m).symm.trans (pin C c v l m),A,a,p⟩

#print axioms branch_pool_collision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
