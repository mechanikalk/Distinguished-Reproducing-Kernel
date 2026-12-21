import BranchRelayCover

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

/-- An arbitrary number of squares at a fixed output entry
    unfolds to a test in the very same column of the unsquared input.
    Any two successful endpoints name the same joint row. -/
theorem branch_relay_unfold (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    let gateWalk := fun h (W : X → X → X → Prop) =>
      ∀ P : X → (X → X → X → Prop) → Prop,
        (∀ k, SameRow Q k o → P k (fun i _ z => SameRow gate i z)) →
        (∀ k l (D : X → X → X → Prop), rc_count Q e o k → IntrinsicSum Q k e l → P k D →
          P l (fun i j z => ∃ x, gateStep i j x ∧ D x j z)) → P h W
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J W, twinSteps n J → gateWalk n W →
      ∀ R i j, atGate R i j → ∀ A B, represents A B →
        (J B i j ↔ ∃ z, W i j z ∧ B z j) ∧
        ∀ x y, W i j x → W i j y → B x j → B y j → SameRow gate x y := by
  intro equal blank root gate twin represents twinSteps atGate gateMatch gateStep
  intro gateWalk
  intro t n d two power J W path walk R i j hr A B rep
  obtain ⟨down,up,compare⟩ := branch_relay_walk w ee face sq miss turn t n d two power W walk R i j hr
  have test := branch_relay_read w ee face sq miss turn t n d two power J path R i j hr A B rep
  refine ⟨test.trans ⟨?_,?_⟩,?_⟩
  · intro a
    obtain ⟨z,g,V,v,p⟩ := up A a
    have same := (branch_relay_same w ee face sq miss turn _ _ _ _ v rep).mp (fun _ _ => Iff.rfl)
    exact ⟨z,g,(same z j).mp p⟩
  · rintro ⟨z,g,p⟩
    obtain ⟨S,s,hit⟩ := down z g
    have same := ((branch_relay_cell w ee face sq miss turn S z j hit).2 A).mp ⟨B,rep,p⟩
    exact branch_change Q e o d R S A s same
  intro x y a b p q
  exact (compare A A x y a b ⟨B,rep,p⟩ ⟨B,rep,q⟩).mp (fun _ _ => Iff.rfl)

#print axioms branch_relay_unfold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
