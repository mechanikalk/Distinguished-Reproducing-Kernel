import BranchPoolExtension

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

/-- The row action of a live table preserves and reflects
    whether the starting row is an origin. -/
theorem branch_match_kind (w : rw_marked Q e o f M D P) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let sameKind := fun i j => Origin Q i ↔ Origin Q j
    ∀ A, SameViews Q A → ∀ i j, move A i j → sameKind i j := by
  intro move sameKind
  intro A a i j row
  constructor
  · intro zero k hit
    obtain ⟨z,col⟩ := views_row (views_reverse (views_transpose a)) k
    exact zero z ((col i).mp ((row k).mpr hit))
  intro zero
  rcases ag_classify w i with done|⟨k,hit⟩
  · exact done
  obtain ⟨z,col⟩ := views_row (views_transpose a) k
  exact (zero z ((row z).mp ((col i).mp hit))).elim

#print axioms branch_match_kind
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
