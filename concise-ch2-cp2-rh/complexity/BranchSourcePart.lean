import BranchSourceProbe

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

/-- On the original source, membership in a part of
    the level is exactly the presence of a mark in that part.
    This holds also when the source is live outside the level. -/
theorem branch_source_part (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    ∀ d R b S, (∀ A, level b S A → level d R A) →
      ∀ F T, appears d R F T → (level b S T ↔ ∃ A, level d R A ∧ level b S A ∧ F A) := by
  intro move stage level blank named contact appears
  intro d R b S inside F T source
  have law := (branch_source_record w ee d R T source.1).2
  constructor
  · intro h
    have a := inside _ h
    exact ⟨T,a,h,(source.2 T a).mpr ((law T a).mpr (fun _ _ => Iff.rfl))⟩
  rintro ⟨A,a,u,x⟩
  exact branch_change Q e o b S A T u ((law A a).mp ((source.2 A a).mp x))

#print axioms branch_source_part
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
