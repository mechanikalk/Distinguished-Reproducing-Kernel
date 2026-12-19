import BranchSizeOrder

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

/-- Any two distinct roots exhaust the first split. A terminal at
    the remaining depth determines which root it descends from. -/
theorem branch_two_halves (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun R S => SameViews Q S ∧ equal (ReadThrough Q S S) R
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
        ∀ U, (level m R U ↔ level d S U ∨ level d T U) ∧
          (level d S U → ¬ level d T U) := by
  intro equal move stage level root d m hd dd R S T r s t apart U
  refine ⟨(branch_front w ee hd dd R r U).trans ?_,?_⟩
  · constructor
    · rintro ⟨A,a,_,x,ex,out⟩
      rcases branch_cover w ee R S T r s t apart A a with sa|ta
      · exact .inl ⟨s.1,x,fun j => (sa e j).trans (ex j),out⟩
      exact .inr ⟨t.1,x,fun j => (ta e j).trans (ex j),out⟩
    rintro (p|p)
    · exact ⟨S,s,p⟩
    exact ⟨T,t,p⟩
  exact fun left right =>
    apart ((branch_leaf w ee).2 d S T U U left right (fun _ _ => Iff.rfl))

#print axioms branch_two_halves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
