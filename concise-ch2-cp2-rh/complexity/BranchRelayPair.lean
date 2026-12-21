import BranchRelayRoot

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

/-- Any two representatives of distinct possible rows give the
    same exhaustive two tests. A hit in either test rules out the other. -/
theorem branch_relay_pair (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ i j x y, gateStep i j x → gateStep i j y → ¬ SameRow gate x y →
      (∀ z, gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z) ∧
      ∀ A B, represents A B → (ReadThrough gate B B i j ↔ B x j ∨ B y j) ∧ (B x j → ¬ B y j) := by
  intro equal blank root gate twin represents gateMatch gateStep
  let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
  intro i j x y sx sy apart
  have active : ∃ R, atGate R i j := by
    obtain ⟨A,B,a,row,hit⟩ := sx
    exact ⟨_,_,branch_twin_multiply w ee face _ _ _ _ a a,x,row,hit⟩
  obtain ⟨R,hr⟩ := active
  obtain ⟨u,v,_,_,_,all,_⟩ := branch_relay_two w ee face sq miss turn R i j hr
  have cover (z : X) : gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z := by
    refine ⟨?_,?_⟩
    · intro sz
      rcases (all x).mp sx with a|a
      · have b := ((all y).mp sy).resolve_left (fun c => apart (am_trans (am_rev a) c))
        exact ((all z).mp sz).elim (fun p => .inl (am_trans (am_rev a) p))
          (fun p => .inr (am_trans (am_rev b) p))
      have b := ((all y).mp sy).resolve_right (fun c => apart (am_trans (am_rev a) c))
      exact ((all z).mp sz).elim (fun p => .inr (am_trans (am_rev b) p))
        (fun p => .inl (am_trans (am_rev a) p))
    rintro (xz|yz)
    · exact (branch_relay_shift w ee face x z xz i j).2.mp sx
    exact (branch_relay_shift w ee face y z yz i j).2.mp sy
  refine ⟨cover,?_⟩
  intro A B rep
  have left := branch_relay_test w ee face sq miss turn i j x sx A B rep
  have right := branch_relay_test w ee face sq miss turn i j y sy A B rep
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨z,row,hit⟩
    rcases (cover z).mp ⟨A,B,rep,row,hit⟩ with xz|yz
    · exact .inl (((branch_relay_shift w ee face x z xz i j).1 A B rep).mpr hit)
    exact .inr (((branch_relay_shift w ee face y z yz i j).1 A B rep).mpr hit)
  · rintro (a|b)
    · exact ⟨x,(left.mpr a).1,a⟩
    exact ⟨y,(right.mpr b).1,b⟩
  intro a b
  exact apart (fun k => ((left.mpr a).1 k).symm.trans ((right.mpr b).1 k))

#print axioms branch_relay_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
