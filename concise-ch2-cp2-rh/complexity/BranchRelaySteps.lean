import BranchRelayWalk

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

/-- The reverse walk exists for every recovered height and has no
    other heights. Each step uses exactly a possible intermediate row. -/
theorem branch_relay_steps (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    let gateWalk := fun h (W : X → X → X → Prop) =>
      ∀ P : X → (X → X → X → Prop) → Prop,
        (∀ k, SameRow Q k o → P k (fun i _ z => SameRow gate i z)) →
        (∀ k l (D : X → X → X → Prop), rc_count Q e o k → IntrinsicSum Q k e l → P k D →
          P l (fun i j z => ∃ x, gateStep i j x ∧ D x j z)) → P h W
    ∀ h, rc_count Q e o h ↔ ∃ W, gateWalk h W := by
  intro equal blank root gate twin represents gateMatch gateStep gateWalk
  intro h
  constructor
  · intro hh
    refine rc_induct hh (fun i => ∃ W, gateWalk i W) ?_ ?_
    · exact fun i z => ⟨fun x _ y => SameRow gate x y,fun _ start _ => start i z⟩
    rintro i j hi ⟨W,prev⟩ step
    exact ⟨fun a b z => ∃ x, gateStep a b x ∧ W x b z,fun P start next =>
      next i j W hi step (prev P start next)⟩
  rintro ⟨W,path⟩
  exact path (fun i _ => rc_count Q e o i) (fun _ z => rc_null z)
    (fun _ _ _ hi step _ => rc_succ hi step)

#print axioms branch_relay_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
