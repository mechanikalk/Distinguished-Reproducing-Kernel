import BranchRelayTest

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

/-- The possible intermediate rows of a fixed active square entry
    correspond exactly to the live roots of its original table. -/
theorem branch_relay_step (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    ∀ R i j, atGate R i j →
      (∀ z, gateStep i j z → ∃ A, root R A ∧ atGate A z j) ∧
      (∀ A, root R A → ∃ z, gateStep i j z ∧ atGate A z j) ∧
      ∀ A U x y, gateStep i j x → gateStep i j y → atGate A x j → atGate U y j →
        (equal A U ↔ SameRow gate x y) := by
  intro equal blank root gate twin represents atGate gateMatch gateStep
  intro R i j hr
  have pin := (branch_relay_cell w ee face sq miss turn R i j hr).2
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨A,B,a,row,p⟩
    have here : atGate A z j := ⟨B,a,p⟩
    have live := (branch_relay_cell w ee face sq miss turn A z j here).1
    have found : atGate (ReadThrough Q A A) i j :=
      ⟨_,branch_twin_multiply w ee face _ _ _ _ a a,z,row,p⟩
    exact ⟨A,⟨live,fun u v => ((pin _).mp found u v).symm⟩,here⟩
  · intro A a
    obtain ⟨B,b,_⟩ := (branch_twin_total w ee face sq miss turn A).mp (.inl a.1)
    obtain ⟨V,v,hit⟩ := (pin (ReadThrough Q A A)).mpr (fun x y => (a.2 x y).symm)
    have prod := branch_twin_multiply w ee face _ _ _ _ b b
    have same := (branch_relay_same w ee face sq miss turn _ _ _ _ v prod).mp (fun _ _ => Iff.rfl)
    obtain ⟨z,row,p⟩ := (same i j).mp hit
    exact ⟨z,⟨A,B,b,row,p⟩,B,b,p⟩
  rintro A U x y first second ⟨B,b,p⟩ ⟨V,v,q⟩
  have left := ((branch_relay_test w ee face sq miss turn i j x first A B b).mpr p).1
  have right := ((branch_relay_test w ee face sq miss turn i j y second U V v).mpr q).1
  constructor
  · intro eq k
    have same := (branch_relay_same w ee face sq miss turn _ _ _ _ b v).mp eq
    exact (left k).symm.trans ((same i k).trans (right k))
  intro xy
  have hit := ((branch_relay_shift w ee face x y xy i j).1 U V v).mpr q
  exact ((branch_relay_cell w ee face sq miss turn A x j ⟨B,b,p⟩).2 U).mp ⟨V,v,hit⟩

#print axioms branch_relay_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
