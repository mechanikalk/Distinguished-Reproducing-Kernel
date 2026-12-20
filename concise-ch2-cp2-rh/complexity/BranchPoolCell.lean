import BranchSourceReturn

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

/-- A pooled cell is uniformly absent or reads one
    specified parent for every stable marking. -/
theorem branch_pool_cell (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    ∀ d, rc_count Q e o d → ∀ R, SameViews Q R → ∀ i j,
        (∀ F, ¬ raw d R F i j) ∨ ∃ A, level d R A ∧ ∀ F, stable F → (raw d R F i j ↔ F A) := by
  intro equal move stage level stable raw
  intro d hd R r i j
  rcases branch_occurs w ee d hd R r i j with yes|no
  · obtain ⟨A,a,hit⟩ := yes
    have pin := (branch_identify w ee (branch_last Q e o d R A a)).2 i j hit
    refine .inr ⟨A,a,?_⟩
    intro F f
    refine ⟨?_,fun x => ⟨A,a,x,hit⟩⟩
    rintro ⟨B,b,y,h⟩
    exact (f A B ((pin B (branch_last Q e o d R B b)).mp h)).mpr y
  refine .inl ?_
  rintro F ⟨A,a,_,hit⟩
  exact no ⟨A,a,hit⟩

#print axioms branch_pool_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
