import BranchTwinApart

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

/-- Either orientation of a positive entry can be read on the original
    face by changing just its column name within the joint row. -/
theorem branch_twin_align (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    ∀ i j, gate i j → ∃ z, SameRow gate j z ∧ Q i z := by
  intro gate
  intro i j hit
  rcases hit with a|b
  · exact ⟨j,fun _ => Iff.rfl,a⟩
  obtain ⟨z,jz,_⟩ := (an_group w).inverse j
  have other : Links K j i := b.elim Or.inr Or.inl
  exact ⟨z,(branch_twin_rows w ee face j z).mpr (.inr jz),
    w.1 _ _ (((face j z).mp jz i).mp other)⟩

#print axioms branch_twin_align
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
