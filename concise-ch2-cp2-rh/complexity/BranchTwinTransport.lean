import BranchTwinWitness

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

/-- A complete row match transports to the union on both sides. -/
theorem branch_twin_transport (w : rw_marked Q e o f M D P)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    ∀ U i x, move U i x → ∀ j, twin U i j ↔ gate x j := by
  intro move gate twin
  intro U i x row j
  have law : ReadThrough Q U (Links K) i j ↔ Links K x j :=
    views_through (branch_compact w face) row
  exact ⟨fun h => h.elim (fun a => .inl ((row j).mp a)) (fun b => .inr (law.mp b)),
    fun h => h.elim (fun a => .inl ((row j).mpr a)) (fun b => .inr (law.mpr b))⟩

#print axioms branch_twin_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
