import BranchFiberCross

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

/-- Extend a reading of live tables to an agreement preserving map on
    all tables. This handles leaves that no input can reach. -/
theorem branch_fiber_extend (Q : X → X → Prop) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    ∀ f : (X → X → Prop) → X → X → Prop,
      (∀ A B, SameViews Q A → SameViews Q B → equal A B → equal (f A) (f B)) →
      ∃ get, coherent get ∧ ∀ A, SameViews Q A → equal (get A) (f A) := by
  intro equal coherent
  intro f keep
  let get := fun A i j => ∃ U, SameViews Q U ∧ equal A U ∧ f U i j
  refine ⟨get,?_,?_⟩
  · intro A B eq i j
    constructor
    · rintro ⟨U,u,same,hit⟩
      exact ⟨U,u,fun x y => (eq x y).symm.trans (same x y),hit⟩
    rintro ⟨U,u,same,hit⟩
    exact ⟨U,u,fun x y => (eq x y).trans (same x y),hit⟩
  intro A a i j
  refine ⟨?_,fun p => ⟨A,a,fun _ _ => Iff.rfl,p⟩⟩
  rintro ⟨U,u,eq,p⟩
  exact (keep _ _ a u eq i j).mpr p

#print axioms branch_fiber_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
