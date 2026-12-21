import BranchTwinChange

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

/-- Every such chain represents the corresponding ancestor at each
    height. There is no intervening choice of a root or direction. -/
theorem branch_twin_chain (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    ∀ t, IntrinsicSum Q e e t → ∀ h J, twinSteps h J →
      ∀ A B, represents A B → represents (atStage t h A) (J B) := by
  intro equal move stage level blank root atStage gate twin represents
  intro twinSteps
  let named := fun T => SameViews Q T ∨ blank T
  intro t two h J path A B rep
  have source : named A := ((branch_twin_members w ee face sq miss turn A B).mp rep).1
  have chain := branch_source_chain w ee t two
  refine path (fun i W => represents (atStage t i A) (W B)) ?_ ?_
  · intro i io
    refine branch_twin_change Q K A B _ rep ?_
    intro x y
    refine (chain.1 A source x y).symm.trans ?_
    constructor
    · rintro ⟨b,S,p,s,hit⟩
      exact ⟨b,S,rpow_move w p am_refl (am_rev io) am_refl,s,hit⟩
    rintro ⟨b,S,p,s,hit⟩
    exact ⟨b,S,rpow_move w p am_refl io am_refl,s,hit⟩
  intro i j W hi step prev
  have next := branch_twin_multiply w ee face _ _ _ _ prev prev
  have law := (chain.2 i hi).2 j step A source
  have unit : equal (atStage t i A) (ReadThrough Q Q (atStage t i A)) := by
    rcases (chain.2 i hi).1 A source with live|no
    · exact fun x y => (views_through live (i:=x) (fun _ => Iff.rfl)).symm
    intro x y
    refine ⟨fun h => (no x y h).elim,?_⟩
    rintro ⟨z,_,hit⟩
    exact (no z y hit).elim
  have eq := branch_product_congr (Q:=Q)
    (show equal (atStage t i A) (atStage t i A) from fun _ _ => Iff.rfl) unit
  exact branch_twin_change Q K _ _ _ next (fun x y => (eq x y).trans (law x y).symm)

#print axioms branch_twin_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
