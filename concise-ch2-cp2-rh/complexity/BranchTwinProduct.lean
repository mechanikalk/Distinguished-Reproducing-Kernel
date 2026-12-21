import BranchTwinReference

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

/-- One match using the joint reference agrees with taking the
    original product first and retaining its two partners. -/
theorem branch_twin_product (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    ∀ U V, SameViews Q U → SameViews Q V →
      equal (ReadThrough gate (twin U) (twin V)) (twin (ReadThrough Q U V)) := by
  intro equal gate twin
  intro U V u v i j
  obtain ⟨x,ix⟩ := views_row (views_reverse u) i
  obtain ⟨y,xy⟩ := views_row (views_reverse v) x
  have row : ∀ t, ReadThrough Q U V i t ↔ Q y t :=
    fun t => (views_through v ix).trans (xy t)
  exact (views_through (branch_twin_views w ee face V v)
    (branch_twin_transport w face U i x ix)).trans
      ((branch_twin_transport w face V x y xy j).trans
        (branch_twin_transport w face _ i y row j).symm)

#print axioms branch_twin_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
