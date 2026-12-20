import BranchInquiryFull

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

/-- If failure accepts the answer for a chosen parent,
    that parent can be left out of the set. -/
theorem branch_inquiry_omit (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    ∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q p e d → ∀ R C, (∀ F, C F → binary d R F) →
      ∀ h L, answersAt d R C L → ¬ ro_less Q e o h p →
        ∀ A T, level d R A → (∀ F, C F → F A → agreeable L F T) →
        (∀ F, C F → ¬ finds d R F → agreeable L F T) → plan d R C h L := by
  intro equal move stage level stable binary finds indexed agreeable plan
  intro answersAt
  intro t n d p two power step R C inputs h L labels room A T a use silent
  obtain ⟨q,hq,next,idx⟩ := branch_omit w ee t n d two power R A a
  have same := rc_injective w next step am_refl
  refine ⟨fun B => level d R B ∧ ¬ equal A B,q,T,(branch_inquiry_level w ee d R).2 A a,
    fun _ u => u.1,hq,fun lt => room (ro_lt_rows w lt am_refl same),idx,?_,fun _ b => labels _ b.1⟩
  intro F f quiet
  rcases (inputs F f).2 A a with yes|no
  · exact use F f yes
  refine silent F f ?_
  rintro ⟨B,b,x⟩
  exact quiet B ⟨b,fun eq => no (((inputs F f).1 A B eq).mpr x)⟩ x

#print axioms branch_inquiry_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
