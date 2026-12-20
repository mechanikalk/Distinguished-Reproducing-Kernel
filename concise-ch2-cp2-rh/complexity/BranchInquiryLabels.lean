import BranchInquiryPrices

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

/-- An answer valid on each agreement group gives the
    required labels on the marked parts and on the empty part. -/
theorem branch_inquiry_labels (Q : X → X → Prop) (e o : X) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let answersAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∀ A, level d R A → ∃ T, ∀ F, C F → F A → agreeable L F T
    let misses := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∃ T, ∀ F, C F → ¬ finds d R F → agreeable L F T
    let soluble := fun d R (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      ∀ F, binary d R F → ∃ T, ∀ G, binary d R G → sameOn d R F G → agreeable L G T
    ∀ d R C, basic d R C → (∀ F, C F → binary d R F) →
      (∀ F, C F → sparse d R F) → ∀ L, soluble d R L →
        answersAt d R C L ∧ misses d R C L := by
  intro equal move stage level stable binary sameOn finds off point
  intro sparse basic agreeable answersAt misses soluble
  intro d R C base inputs thin L labels
  constructor
  · intro A a
    obtain ⟨T,read⟩ := labels _ (inputs _ (base.2 A a))
    refine ⟨T,?_⟩
    intro F f x
    exact read F (inputs F f) (fun U u =>
      ⟨fun p => ((inputs F f).1 A U p).mp x,fun y => thin F f A U a u x y⟩)
  obtain ⟨T,read⟩ := labels off (inputs off base.1)
  exact ⟨T,fun F f miss => read F (inputs F f)
    (fun A a => ⟨fun p => (p ee).elim,fun x => (miss ⟨A,a,x⟩).elim⟩)⟩

#print axioms branch_inquiry_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
