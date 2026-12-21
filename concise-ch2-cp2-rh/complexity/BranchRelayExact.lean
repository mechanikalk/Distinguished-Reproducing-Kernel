import BranchRelayBlank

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

/-- The smallest number of raw contacts fixing an active answer on
    the blank also suffices for all inputs and every output polarity. -/
theorem branch_relay_exact (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let rawSlots := fun k (H : X → X → X → Prop) =>
      (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
      ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
        ∀ A, atGate A x y → atGate A z l
    let rawAgreement := fun k (H : X → X → X → Prop) (B T : X → X → Prop) =>
      ∀ u x y, rc_count Q e o u → ro_less Q e o u k → H u x y → (B x y ↔ T x y)
    let fixesCell := fun k H (J : (X → X → Prop) → X → X → Prop) i j B =>
      ∀ S T, represents S T → rawAgreement k H B T → (J B i j ↔ J T i j)
    let repBlank := fun (_ _ : X) => ¬ Q e e
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J → ∀ R i j, atGate R i j →
      (∃ H, rawSlots d H ∧ ∀ A B, represents A B → fixesCell d H J i j B) ∧
      ∀ k H, rc_count Q e o k → rawSlots k H → fixesCell k H J i j repBlank →
        ¬ ro_less Q e o k d := by
  intro equal blank root gate twin represents twinSteps atGate rawSlots rawAgreement
  intro fixesCell repBlank
  intro t n d two power J path R i j hr
  obtain ⟨W,walk⟩ := (branch_relay_steps Q e o K n).mp (rpow_count power)
  obtain ⟨H,slots,_,read⟩ :=
    branch_relay_supply w ee face sq miss turn t n d two power J W path walk R i j hr
  refine ⟨⟨H,slots,?_⟩,?_⟩
  · intro A B rep S T next same
    refine (read A B rep).trans (Iff.trans ?_ (read S T next).symm)
    constructor
    · rintro ⟨u,x,y,hu,low,p,hit⟩
      exact ⟨u,x,y,hu,low,p,(same u x y hu low p).mp hit⟩
    rintro ⟨u,x,y,hu,low,p,hit⟩
    exact ⟨u,x,y,hu,low,p,(same u x y hu low p).mpr hit⟩
  intro k G hk good hold
  exact branch_relay_silent w ee face sq miss turn t n d two power J path R i j hr
    k G hk good ((branch_relay_blank Q e o K ee n J path k G i j).mpr hold)

#print axioms branch_relay_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
