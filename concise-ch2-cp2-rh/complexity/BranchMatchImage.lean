import BranchMatchFlip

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

/-- A transported pool without marks matches precisely
    the origins. With several distinct marks, an origin can be
    matched only from an origin and no other name can match. -/
theorem branch_match_image (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    ∀ d R W, poolImage d R W → ∀ F,
      (¬ finds d R F → ∀ i z, move (W F) i z ↔ Origin Q z) ∧
      (finds d R F → ¬ sparse d R F →
        ∀ i z, move (W F) i z ↔ Origin Q i ∧ Origin Q z) := by
  intro equal move stage level finds stream sparse raw poolImage
  rintro d R W ⟨⟨lift,live,faith,image⟩,_⟩ F
  constructor
  · intro no i z
    have absent (k : X) (p : W F i k) : False := by
      obtain ⟨A,a,x,_⟩ := (image F i k).mp p
      exact no ⟨A,a,x⟩
    exact ⟨fun row k h => absent k ((row k).mpr h),
      fun zero k => ⟨fun h => (absent k h).elim,fun h => (zero k h).elim⟩⟩
  rintro ⟨A,a,p⟩ many i z
  have each (B : X → X → Prop) (b : level d R B) (q : F B) (k : X)
      (hit : lift B i k) : W F i k := (image F i k).mpr ⟨B,b,q,hit⟩
  have blankAt (zero : Origin Q i) (k : X) (hit : W F i k) : False := by
    obtain ⟨B,b,_,y⟩ := (image F i k).mp hit
    obtain ⟨l,col⟩ := views_row (views_reverse (views_transpose (live B b))) k
    exact zero l ((col i).mp y)
  constructor
  · intro row
    have no (k : X) (h : Q i k) : False := by
      obtain ⟨l,col⟩ := views_row (views_transpose (live A a)) k
      have same (B : X → X → Prop) (b : level d R B) (q : F B) : equal A B :=
        faith _ _ a b (branch_included_rows w ee _ _ (live A a) (live B b) i l ((col i).mp h) z
          (fun j y => (row j).mp (each A a p j y)) (fun j y => (row j).mp (each B b q j y)))
      exact many (fun B C b c q r j x => (same B b q j x).symm.trans (same C c r j x))
    exact ⟨no,fun k h => blankAt no k ((row k).mpr h)⟩
  rintro ⟨x,y⟩ k
  exact ⟨fun h => (blankAt x k h).elim,fun h => (y k h).elim⟩

#print axioms branch_match_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
