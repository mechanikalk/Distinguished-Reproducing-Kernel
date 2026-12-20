import BranchMatchTransport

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

/-- Reversal preserves the three alternatives even with
    direction and row agreement available. -/
theorem branch_match_flip (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let flip := fun (A : X → X → Prop) i j => A j i
    let poolImage := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∃ lift, (∀ A, level d R A → SameViews Q (lift A)) ∧
        (∀ A B, level d R A → level d R B → equal (lift A) (lift B) → equal A B) ∧
        ∀ F, equal (W F) (stream d R lift F)) ∧
      ∀ i j, ∃ x y, ∀ F, W F i j ↔ raw d R F x y
    let fixedLive := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
      ∃ S, SameViews Q S ∧ ∀ F, equal (W F) S
    let sameKind := fun i j => Origin Q i ↔ Origin Q j
    let fixedSide := fun B : X → X → Prop =>
      (∀ i j, SameRow Q i j → ∀ k, B i k ↔ B j k) ∧ (∀ i j, ¬ move B i j) ∧
      ∀ i j k, Origin Q i → sameKind j k → (B i j ↔ B i k)
    let blocked := fun B => fixedSide B ∧ fixedSide (flip B) ∧ ∀ i j, B i j ∨ ¬ B i j
    let flat := fun S : X → X → Prop =>
      (∀ i j k l, sameKind i k → sameKind j l → (S i j ↔ S k l)) ∧ ∀ i j, S i j ∨ ¬ S i j
    let batch := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, C F → ¬ finds d R F) ∨ (∀ F, C F → finds d R F ∧ ¬ sparse d R F)
    let steady := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ C, batch d R C → ∃ S, (blocked S ∨ flat S) ∧ ∀ F, C F → equal (W F) S
    let matchForm := fun d R W => fixedLive W ∨ poolImage d R W ∨ steady d R W
    ∀ d R W, matchForm d R W → matchForm d R (fun F => flip (W F)) := by
  intro equal move stage level finds stream sparse raw flip poolImage
  intro fixedLive sameKind fixedSide blocked flat batch steady matchForm
  rintro d R W (⟨S,s,eq⟩|⟨⟨lift,live,faith,image⟩,read⟩|other)
  · exact .inl ⟨flip S,(branch_transport w ee S s).2.1,fun F i j => eq F j i⟩
  · refine .inr (.inl ⟨⟨fun A => flip (lift A),?_,?_,?_⟩,fun i j => read j i⟩)
    · exact fun A a => (branch_transport w ee _ (live A a)).2.1
    · exact fun A B a b h => faith A B a b (fun i j => h j i)
    exact fun F i j => image F j i
  refine .inr (.inr ?_)
  intro C group
  obtain ⟨S,kind,eq⟩ := other C group
  refine ⟨flip S,?_,fun F f i j => eq F f j i⟩
  rcases kind with b|b
  · exact .inl ⟨b.2.1,b.1,fun i j => b.2.2 j i⟩
  exact .inr ⟨fun i j k l x y => b.1 j i l k y x,fun i j => b.2 j i⟩

#print axioms branch_match_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
