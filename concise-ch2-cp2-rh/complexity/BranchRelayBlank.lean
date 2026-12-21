import BranchRelayStable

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

/-- Holding the answer fixed at the blank requires exactly the same
    implication as excluding all successful inputs that miss the chosen cells. -/
theorem branch_relay_blank (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (ee : Q e e) :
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
    let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
      ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
    let quietAt := fun k H (J : (X → X → Prop) → X → X → Prop) i j =>
      ∀ A B, represents A B → ¬ rawHit k H B → ¬ J B i j
    let rawAgreement := fun k (H : X → X → X → Prop) (B T : X → X → Prop) =>
      ∀ u x y, rc_count Q e o u → ro_less Q e o u k → H u x y → (B x y ↔ T x y)
    let fixesCell := fun k H (J : (X → X → Prop) → X → X → Prop) i j B =>
      ∀ S T, represents S T → rawAgreement k H B T → (J B i j ↔ J T i j)
    let repBlank := fun (_ _ : X) => ¬ Q e e
    ∀ n J, twinSteps n J → ∀ k H i j,
      (quietAt k H J i j ↔ fixesCell k H J i j repBlank) := by
  intro equal blank root gate twin represents twinSteps rawHit quietAt rawAgreement
  intro fixesCell repBlank
  intro n J path k H i j
  have empty : blank (J repBlank) := by
    refine path (fun _ D => blank (D repBlank)) (fun _ _ _ _ p => p ee) ?_
    rintro _ _ _ _ _ ih x y ⟨u,_,p⟩
    exact ih u y p
  constructor
  · intro no S T rep same
    refine ⟨fun p => (empty i j p).elim,?_⟩
    intro p
    refine (no S T rep ?_ p).elim
    rintro ⟨u,x,y,hu,low,mark,hit⟩
    exact (same u x y hu low mark).mpr hit ee
  intro hold S T rep no yes
  refine empty i j ((hold S T rep ?_).mpr yes)
  intro u x y hu low mark
  exact ⟨fun p => (p ee).elim,fun p => (no ⟨u,x,y,hu,low,mark,p⟩).elim⟩

#print axioms branch_relay_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
