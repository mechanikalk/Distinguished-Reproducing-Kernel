import BranchPoolProduct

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

/-- Every expression from the same unchanged union
    has a fixed live value, transports the original cells, or
    can have a positive entry only for a single marked parent up to agreement. -/
theorem branch_pool_normal (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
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
    ∀ d R W, poolTerm d R W → poolForm d R W := by
  intro equal move stage level finds blank named stream sparse raw
  intro flip poolTerm poolImage onlySingle fixedLive poolForm
  intro d R W tree
  refine tree (poolForm d R) ?_ ?_ (branch_pool_flip w ee d R) (branch_pool_product w ee d R)
  · exact .inr (.inl ⟨⟨fun A => A,branch_last Q e o d R,fun _ _ _ _ h => h,
      fun _ _ _ => Iff.rfl⟩,fun i j => ⟨i,j,fun _ => Iff.rfl⟩⟩)
  rintro S (s|no)
  · exact .inl ⟨S,s,fun _ _ _ => Iff.rfl⟩
  exact .inr (.inr (fun _ i j hit => (no i j hit).elim))

#print axioms branch_pool_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
