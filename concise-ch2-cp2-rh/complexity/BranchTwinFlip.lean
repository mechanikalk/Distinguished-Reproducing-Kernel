import BranchTwinMultiply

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

/-- Exchanging rows and columns in both tables keeps the representation. -/
theorem branch_twin_flip (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let flip := fun (A : X → X → Prop) i j => A j i
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    ∀ A B, represents A B → represents (flip A) (flip B) := by
  intro equal blank root flip twin represents
  rintro A B (⟨a,b⟩|⟨U,⟨u,sq⟩,eq⟩)
  · exact .inl ⟨fun i j => a j i,fun i j => b j i⟩
  have v := (branch_transport w ee U u).2.1
  have k := branch_compact w face
  have sym : equal (flip (Links K)) (Links K) :=
    fun _ _ => ⟨fun h => h.elim Or.inr Or.inl,fun h => h.elim Or.inr Or.inl⟩
  have change := branch_product_congr (Q:=Q) sym
    (show equal (flip U) (flip U) from fun _ _ => Iff.rfl)
  refine .inr ⟨flip U,⟨v,?_⟩,?_⟩
  · intro i j
    exact (branch_trace_reverse w ee U U u u i j).symm.trans (sq j i)
  intro i j
  have rev := (branch_trace_reverse w ee U (Links K) u k i j).trans
    ((change i j).trans (branch_commute w ee k v i j))
  refine (eq j i).trans ?_
  constructor
  · rintro (hit|hit)
    · exact .inl hit
    exact .inr (rev.mp hit)
  rintro (hit|hit)
  · exact .inl hit
  exact .inr (rev.mpr hit)

#print axioms branch_twin_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
