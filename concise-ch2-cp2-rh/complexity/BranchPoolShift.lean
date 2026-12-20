import BranchPoolCell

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

/-- A fixed live left factor transports every member
    of the pool injectively. Each entry still reads one original
    cell at a position chosen before the marks. -/
theorem branch_pool_shift (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    ∀ d R U V, fixedLive U → poolImage d R V →
      poolImage d R (fun F => ReadThrough Q (U F) (V F)) := by
  intro equal move stage level stream raw poolImage fixedLive
  rintro d R U V ⟨S,s,fixed⟩ ⟨⟨lift,live,faith,image⟩,read⟩
  let next := fun A => ReadThrough Q S (lift A)
  have shift (F : (X → X → Prop) → Prop) :
      equal (ReadThrough Q (U F) (V F)) (stream d R next F) := by
    intro i j
    refine (branch_product_congr (Q:=Q) (fixed F) (image F) i j).trans ?_
    constructor
    · rintro ⟨z,row,A,a,p,hit⟩
      exact ⟨A,a,p,z,row,hit⟩
    rintro ⟨A,a,p,z,row,hit⟩
    exact ⟨z,row,A,a,p,hit⟩
  refine ⟨⟨next,fun A a => views_product w.1 s (live A a),?_,shift⟩,?_⟩
  · intro A B a b same
    exact faith A B a b (branch_cancel_table w ee s (live A a) (live B b) same)
  intro i j
  obtain ⟨z,row⟩ := views_row (views_reverse s) i
  obtain ⟨x,y,entry⟩ := read z j
  refine ⟨x,y,?_⟩
  intro F
  refine (shift F i j).trans (Iff.trans ?_ (((image F z j).symm).trans (entry F)))
  constructor
  · rintro ⟨A,a,p,hit⟩
    exact ⟨A,a,p,(views_through (live A a) row).mp hit⟩
  rintro ⟨A,a,p,hit⟩
  exact ⟨A,a,p,z,row,hit⟩

#print axioms branch_pool_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
