import BranchRelayRead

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

/-- The final rows of the walk are indexed by the recovered power,
    counting together exactly the names that agree on the gate. -/
theorem branch_relay_count (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let gateWalk := fun h (W : X → X → X → Prop) =>
      ∀ P : X → (X → X → X → Prop) → Prop,
        (∀ k, SameRow Q k o → P k (fun i _ z => SameRow gate i z)) →
        (∀ k l (D : X → X → X → Prop), rc_count Q e o k → IntrinsicSum Q k e l → P k D →
          P l (fun i j z => ∃ x, gateStep i j x ∧ D x j z)) → P h W
    let indexedGate := fun d (F : X → Prop) =>
      ∃ I : X → X → Prop,
        (∀ u, rc_count Q e o u → ro_less Q e o u d → ∃ x, I u x) ∧
        (∀ x, F x ↔ ∃ u, I u x) ∧
        ∀ u x, I u x → rc_count Q e o u ∧ ro_less Q e o u d ∧
          ∀ v y, I v y → (SameRow Q u v ↔ SameRow gate x y)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ W, gateWalk n W →
      ∀ R i j, atGate R i j → indexedGate d (W i j) := by
  intro equal blank root gate twin represents atGate gateMatch gateStep gateWalk
  intro indexedGate
  intro t n d two power W path R i j hr
  obtain ⟨down,up,compare⟩ := branch_relay_walk w ee face sq miss turn t n d two power
    W path R i j hr
  have r := (branch_relay_cell w ee face sq miss turn R i j hr).1
  obtain ⟨I,full,onto,faith⟩ := branch_index_level w ee t n d two power R r
  refine ⟨fun u x => W i j x ∧ ∃ A, I u A ∧ atGate A x j,?_,?_,?_⟩
  · intro u hu low
    obtain ⟨A,a⟩ := full u hu low
    obtain ⟨x,walk,hit⟩ := up A ((onto A).mpr ⟨u,a⟩)
    exact ⟨x,walk,A,a,hit⟩
  · intro x
    refine ⟨?_,fun h => ?_⟩
    · intro walk
      obtain ⟨A,a,hit⟩ := down x walk
      obtain ⟨u,atU⟩ := (onto A).mp a
      exact ⟨u,walk,A,atU,hit⟩
    obtain ⟨_,walk,_⟩ := h
    exact walk
  rintro u x ⟨walk,A,a,hit⟩
  obtain ⟨hu,low,pin⟩ := faith u A a
  refine ⟨hu,low,?_⟩
  rintro v y ⟨other,U,b,seen⟩
  exact (pin v U b).trans (compare A U x y walk other hit seen)

#print axioms branch_relay_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
