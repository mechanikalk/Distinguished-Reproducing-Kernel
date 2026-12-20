import BranchSourceClassify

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

/-- Conversely every contained level really is one
    reading on the supplied table. Choose the column independently
    of the level depth and of all input marks. -/
theorem branch_source_lift (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F T, appears d R F T → (J T i j ↔ B F)
    ∀ d R S, SameViews Q S → ∃ j, Contact.A Q e j ∧
      ∀ t h b, rpow_at Q e o t h b → (∀ A, level b S A → level d R A) →
        observes d R (atStage t h) e j (fun F => ∃ A, level d R A ∧ level b S A ∧ F A) := by
  intro move stage level blank named contact appears atStage observes
  intro d R S s
  obtain ⟨j,axis,_,law⟩ := branch_source_axis w ee S s
  refine ⟨j,axis,?_⟩
  intro t h b size inside F T u
  exact (law t h b size T).trans (branch_source_part w ee d R b S inside F T u)

#print axioms branch_source_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
