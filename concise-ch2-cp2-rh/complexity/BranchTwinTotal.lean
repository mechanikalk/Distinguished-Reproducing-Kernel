import BranchTwinPath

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

/-- Each named table admits one and only one partner union, up to
    agreement of entries. All represented cells recover the parent as well. -/
theorem branch_twin_total (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    ∀ A, named A ↔ ∃ B, represents A B ∧
      ∀ C E, represents C E → (equal A C ↔ equal B E) := by
  intro equal blank named root twin represents
  intro A
  constructor
  · intro a
    let B := fun i j => ∃ U, root A U ∧ U i j
    have rep := (branch_twin_members w ee face sq miss turn A B).mpr ⟨a,fun _ _ => Iff.rfl⟩
    refine ⟨B,rep,?_⟩
    intro C E other
    constructor
    · intro same i j
      obtain ⟨x,y,read⟩ := (branch_twin_cells w ee face sq miss turn i j).2
      exact (read A B rep).trans ((same x y).trans (read C E other).symm)
    intro same i j
    obtain ⟨x,y,read⟩ := (branch_twin_cells w ee face sq miss turn i j).1
    exact (read A B rep).trans ((same x y).trans (read C E other).symm)
  rintro ⟨B,rep,_⟩
  exact ((branch_twin_members w ee face sq miss turn A B).mp rep).1

#print axioms branch_twin_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
