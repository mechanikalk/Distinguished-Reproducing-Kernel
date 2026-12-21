import BranchTwinAxis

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

/-- The joint table is symmetric and is itself obtained by retaining
    both partners over the original unit. -/
theorem branch_twin_symmetry (w : rw_marked Q e o f M D P)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    ∀ i j, (gate i j → gate j i) ∧ (twin Q i j ↔ gate i j) := by
  intro gate twin
  intro i j
  constructor
  · rintro (hit|hit)
    · exact .inl (w.1 _ _ hit)
    rcases hit with a|a
    · exact .inr (.inr a)
    exact .inr (.inl a)
  have q : ReadThrough Q Q (Links K) i j ↔ Links K i j :=
    views_through (branch_compact w face) (i:=i) (fun _ => Iff.rfl)
  exact ⟨fun h => h.elim Or.inl (fun a => .inr (q.mp a)),
    fun h => h.elim Or.inl (fun a => .inr (q.mpr a))⟩

#print axioms branch_twin_symmetry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
