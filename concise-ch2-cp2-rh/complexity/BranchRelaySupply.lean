import BranchRelayLiteral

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

/-- The endpoints supply a list of raw cells with no false
    positives. Every slot can be read in the original output column. -/
theorem branch_relay_supply (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let rawSlots := fun k (H : X → X → X → Prop) =>
      (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
      ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
        ∀ A, atGate A x y → atGate A z l
    let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
      ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J W, twinSteps n J → gateWalk n W → ∀ R i j, atGate R i j →
      ∃ H, rawSlots d H ∧ (∀ u x y, H u x y → W i j x ∧
        ∀ A B, represents A B → (B x y ↔ B x j)) ∧
        ∀ A B, represents A B → (J B i j ↔ rawHit d H B) := by
  intro equal blank root gate twin represents twinSteps atGate gateMatch gateStep
  intro gateWalk rawSlots rawHit
  intro t n d two power J W path walk R i j hr
  obtain ⟨I,full,onto,faith⟩ :=
    branch_relay_count w ee face sq miss turn t n d two power W walk R i j hr
  let H := fun u x y => I u x ∧ ∀ A, atGate A x y ↔ atGate A x j
  have read (u x y : X) (p : H u x y) (A B : X → X → Prop) (rep : represents A B) :
      B x y ↔ B x j := by
    have lit := branch_relay_literal w ee face sq miss turn A B rep
    exact (lit x y).2.trans ((p.2 A).trans (lit x j).2.symm)
  refine ⟨H,⟨?_,?_⟩,fun u x y p => ⟨(onto x).mpr ⟨u,p.1⟩,read u x y p⟩,?_⟩
  · intro u hu low
    obtain ⟨x,p⟩ := full u hu low
    exact ⟨x,j,p,fun _ => Iff.rfl⟩
  · rintro u v x y z l ⟨a,p⟩ ⟨b,q⟩ uv A hit
    have eq := ((faith u x a).2.2 v z b).mp uv
    exact (q A).mpr (((branch_relay_rows w ee face x z eq j).1 A).mp ((p A).mp hit))
  intro A B rep
  have law := (branch_relay_unfold w ee face sq miss turn t n d two power J W path walk R i j hr A B rep).1
  refine law.trans ⟨?_,?_⟩
  · rintro ⟨z,go,hit⟩
    obtain ⟨u,uz⟩ := (onto z).mp go
    obtain ⟨hu,low,_⟩ := faith u z uz
    exact ⟨u,z,j,hu,low,⟨uz,fun _ => Iff.rfl⟩,hit⟩
  rintro ⟨u,x,y,_,_,p,hit⟩
  exact ⟨x,(onto x).mpr ⟨u,p.1⟩,(read u x y p A B rep).mp hit⟩

#print axioms branch_relay_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
