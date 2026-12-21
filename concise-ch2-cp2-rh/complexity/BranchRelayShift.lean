import BranchRelaySame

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

/-- Names of the same joint row can replace one another in a
    represented column and as the intermediate name of a square. -/
theorem branch_relay_shift (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    ∀ x y, SameRow gate x y → ∀ i j,
      (∀ A B, represents A B → (B x j ↔ B y j)) ∧ (gateStep i j x ↔ gateStep i j y) := by
  intro equal blank root gate twin represents gateMatch gateStep
  intro x y eq i j
  have change (A B : X → X → Prop) (rep : represents A B) : B x j ↔ B y j := by
    rcases rep with ⟨_,b⟩|⟨U,u,same⟩
    · exact ⟨fun p => (b x j p).elim,fun p => (b y j p).elim⟩
    have live := branch_twin_views w ee face U u.1
    exact (same x j).trans ((views_equal live eq j).trans (same y j).symm)
  refine ⟨change,?_⟩
  constructor
  · rintro ⟨A,B,rep,row,p⟩
    exact ⟨A,B,rep,fun k => (row k).trans (eq k),(change A B rep).mp p⟩
  rintro ⟨A,B,rep,row,p⟩
  exact ⟨A,B,rep,fun k => (row k).trans (eq k).symm,(change A B rep).mpr p⟩

#print axioms branch_relay_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
