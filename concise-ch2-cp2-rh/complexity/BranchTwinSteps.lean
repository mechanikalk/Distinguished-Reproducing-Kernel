import BranchTwinCells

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

/-- A chain with just the input and repeated self-composition exists
    exactly at the recovered counts. -/
theorem branch_twin_steps (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) :
    let gate := fun i j => Q i j ∨ Links K i j
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    ∀ h, rc_count Q e o h ↔ ∃ J, twinSteps h J := by
  intro gate twinSteps
  intro h
  constructor
  · intro hh
    refine rc_induct hh (fun i => ∃ J, twinSteps i J) ?_ ?_
    · exact fun i z => ⟨fun U => U,fun _ start _ => start i z⟩
    rintro i j hi ⟨A,prev⟩ step
    exact ⟨fun U => ReadThrough gate (A U) (A U),fun P start next =>
      next i j A hi step (prev P start next)⟩
  rintro ⟨J,path⟩
  exact path (fun i _ => rc_count Q e o i) (fun _ z => rc_null z)
    (fun _ _ _ hi step _ => rc_succ hi step)

#print axioms branch_twin_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
