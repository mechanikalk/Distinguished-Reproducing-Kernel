import BranchRelayUnfold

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

/-- For each possible intermediate row a single triple of positive
    columns works on every input taking this branch. -/
theorem branch_relay_triple (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    ∀ i j z, gateStep i j z →
      ∃ a b c, gate z a ∧ gate z b ∧ gate z c ∧ ¬ SameRow gate a b ∧
        ¬ SameRow gate a c ∧ ¬ SameRow gate b c ∧
        ∀ A B, represents A B → B z j → B i a ∧ B i b ∧ B i c := by
  intro equal blank root gate twin represents gateMatch gateStep
  intro i j z step
  have live : ∃ k, gate z k := by
    obtain ⟨A,B,rep,_,hit⟩ := step
    rcases rep with ⟨_,no⟩|⟨U,u,same⟩
    · exact (no z j hit).elim
    obtain ⟨k,col⟩ := views_row (views_reverse
      (views_transpose (branch_twin_views w ee face U u.1))) j
    exact ⟨k,(col z).mp ((same z j).mp hit)⟩
  obtain ⟨a,b,c,x,y,v,ab,ac,bc,_⟩ := branch_twin_extend w ee face z live
  refine ⟨a,b,c,x,y,v,ab,ac,bc,?_⟩
  intro A B rep hit
  have row := ((branch_relay_test w ee face sq miss turn i j z step A B rep).mpr hit).1
  exact ⟨(row a).mpr x,(row b).mpr y,(row c).mpr v⟩

#print axioms branch_relay_triple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
