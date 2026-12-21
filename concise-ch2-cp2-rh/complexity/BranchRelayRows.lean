import BranchRelayShift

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

/-- The initial row name also matters only up to joint row agreement. -/
theorem branch_relay_rows (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    ∀ x y, SameRow gate x y → ∀ j,
      (∀ A, atGate A x j ↔ atGate A y j) ∧ ∀ z, gateStep x j z ↔ gateStep y j z := by
  intro equal blank root gate twin represents atGate gateMatch gateStep
  intro x y eq j
  have same (k : X) := (branch_relay_shift w ee face x y eq x k).1
  constructor
  · intro A
    constructor
    · rintro ⟨B,b,p⟩
      exact ⟨B,b,(same j A B b).mp p⟩
    rintro ⟨B,b,p⟩
    exact ⟨B,b,(same j A B b).mpr p⟩
  intro z
  constructor
  · rintro ⟨A,B,b,row,p⟩
    exact ⟨A,B,b,fun k => (same k A B b).symm.trans (row k),p⟩
  rintro ⟨A,B,b,row,p⟩
  exact ⟨A,B,b,fun k => (same k A B b).trans (row k),p⟩

#print axioms branch_relay_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
