import BranchInquiryLevel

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

/-- Testing all parents is sufficient for any request
    with a common answer on each marked part and a common
    answer on failures. -/
theorem branch_inquiry_full (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let plan := fun d R (C : ((X → X → Prop) → Prop) → Prop) h L =>
      ∃ H k T, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
        ¬ ro_less Q e o h k ∧ indexed k H ∧
        (∀ F, C F → (∀ A, H A → ¬ F A) → agreeable L F T) ∧
        ∀ A, H A → ∃ U, ∀ F, C F → F A → agreeable L F U
    let answersAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∀ A, level d R A → ∃ T, ∀ F, C F → F A → agreeable L F T
    let misses := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∃ T, ∀ F, C F → ¬ finds d R F → agreeable L F T
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C h L, answersAt d R C L → misses d R C L →
        ¬ ro_less Q e o h d → plan d R C h L := by
  intro equal move stage level stable binary finds indexed agreeable plan
  intro answersAt misses
  rintro t n d two power R r C h L labels ⟨T,silent⟩ room
  refine ⟨level d R,d,T,(branch_inquiry_level w ee d R).1,fun _ a => a,
    (branch_power_cancel w two power).1,room,branch_index_level w ee t n d two power R r,?_,labels⟩
  intro F f quiet
  refine silent F f ?_
  rintro ⟨A,a,x⟩
  exact quiet A a x

#print axioms branch_inquiry_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
