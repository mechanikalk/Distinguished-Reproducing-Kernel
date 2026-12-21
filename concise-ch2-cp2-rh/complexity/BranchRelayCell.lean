import BranchReachReturn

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

/-- Any represented hit fixes the original table. Conversely the same
    original table gives the same hit, regardless of its representation. -/
theorem branch_relay_cell (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ R i j, atGate R i j → SameViews Q R ∧ ∀ A, atGate A i j ↔ equal R A := by
  intro equal blank root twin represents atGate
  rintro R i j ⟨B,rep,hit⟩
  obtain ⟨U,u,p⟩ := (((branch_twin_members w ee face sq miss turn R B).mp rep).2 i j).mp hit
  refine ⟨views_congr (views_product w.1 u.1 u.1) u.2,?_⟩
  intro A
  refine ⟨?_,fun eq => ⟨B,branch_twin_change Q K R B A rep eq,hit⟩⟩
  rintro ⟨V,v,q⟩
  have same := (branch_twin_pin w ee face sq miss turn U u.1 i j p A V v).mp q
  exact fun x y => (u.2 x y).symm.trans (same x y)

#print axioms branch_relay_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
