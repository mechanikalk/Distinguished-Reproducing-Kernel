import BranchInquiryTriangle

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

/-- Every live or blank source defines a definite
    marking. On the eligible level positive contact is exactly
    agreement with the source. -/
theorem branch_source_record (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    ∀ d R T, named T → oneSource d R (fun A => contact A T) ∧
      ∀ A, level d R A → (contact A T ↔ equal A T) := by
  intro equal move stage level stable binary blank named contact appears
  intro oneSource
  intro d R T form
  have law (A : X → X → Prop) (a : level d R A) : contact A T ↔ equal A T := by
    obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee (branch_last Q e o d R A a)
    refine ⟨?_,fun eq => ⟨e,j,hit,(eq e j).mp hit⟩⟩
    rintro ⟨u,v,p,q⟩
    exact (pin u v p T (form.resolve_right (fun no => no u v q))).mp q
  refine ⟨⟨⟨?_,?_⟩,T,form,fun _ _ => Iff.rfl⟩,law⟩
  · intro A B eq
    constructor
    · rintro ⟨i,j,p,q⟩
      exact ⟨i,j,(eq i j).mp p,q⟩
    rintro ⟨i,j,p,q⟩
    exact ⟨i,j,(eq i j).mpr p,q⟩
  intro A a
  rcases form with live|empty
  · obtain ⟨j,hit⟩ := (branch_identify w ee live).1
    rcases (branch_binary_entry w ee d R e j).2 A a with yes|no
    · exact .inl ⟨e,j,yes,hit⟩
    exact .inr (fun p => no (((law A a).mp p e j).mpr hit))
  refine .inr ?_
  rintro ⟨i,j,_,q⟩
  exact empty i j q

#print axioms branch_source_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
