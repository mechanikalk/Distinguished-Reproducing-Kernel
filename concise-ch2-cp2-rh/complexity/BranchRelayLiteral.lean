import BranchRelayWidth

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

/-- A raw cell on a represented input is definite and its answer
    is exactly the represented contact of the original table. -/
theorem branch_relay_literal (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    ∀ A B, represents A B → ∀ i j, (B i j ∨ ¬ B i j) ∧ (B i j ↔ atGate A i j) := by
  intro equal blank root twin represents atGate
  intro A B rep i j
  refine ⟨?_,⟨fun p => ⟨B,rep,p⟩,?_⟩⟩
  · obtain ⟨x,y,read⟩ := (branch_twin_cells w ee face sq miss turn i j).2
    have law := read A B rep
    rcases ((branch_twin_members w ee face sq miss turn A B).mp rep).1 with live|no
    · obtain ⟨z,row⟩ := views_row (views_reverse live) x
      rcases branch_cases w ee z y with yes|missed
      · exact .inl (law.mpr ((row y).mpr yes))
      exact .inr (fun p => missed ((row y).mp (law.mp p)))
    exact .inr (fun p => no x y (law.mp p))
  rintro ⟨V,v,p⟩
  have same := (branch_relay_same w ee face sq miss turn A V A B v rep).mp (fun _ _ => Iff.rfl)
  exact (same i j).mp p

#print axioms branch_relay_literal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
