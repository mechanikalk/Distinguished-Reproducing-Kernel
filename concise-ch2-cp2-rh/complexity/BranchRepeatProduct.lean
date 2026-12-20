import BranchRepeatBound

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

/-- Doubling the count over the squared base retains each terminal.
    In a product of two pairs the middle factors can be exchanged. -/
theorem branch_repeat_product (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let square := fun U => ReadThrough Q U U
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      (∀ R U, level d R U → level m (square R) U) ∧
      ∀ S T U V, SameViews Q S → SameViews Q T → SameViews Q U → SameViews Q V →
        equal (ReadThrough Q (ReadThrough Q S T) (ReadThrough Q U V))
          (ReadThrough Q (ReadThrough Q S U) (ReadThrough Q T V)) := by
  intro equal move stage level square d m hd dd
  refine ⟨?_,branch_four w ee⟩
  intro R U u
  refine (branch_project w d m hd dd (square R) U).mpr ⟨branch_last Q e o d R U u,?_⟩
  exact (branch_terminal_product w ee d R R U U u u (square R)).mpr (fun _ _ => Iff.rfl)

#print axioms branch_repeat_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
