import BranchRelaySupply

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

/-- A finite list has a definite answer even when a cell or an
    index has several names. No decision about membership in the list is used. -/
theorem branch_relay_definite (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let rawSlots := fun k (H : X → X → X → Prop) =>
      (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
      ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
        ∀ A, atGate A x y → atGate A z l
    let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
      ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
    ∀ k H, rc_count Q e o k → rawSlots k H → ∀ A B, represents A B →
      rawHit k H B ∨ ¬ rawHit k H B := by
  intro equal blank root twin represents atGate rawSlots rawHit
  intro k H hk
  refine rc_induct hk (fun m => rawSlots m H → ∀ A B, represents A B →
    rawHit m H B ∨ ¬ rawHit m H B) ?_ ?_
  · intro m zero _ A B _
    refine .inr ?_
    rintro ⟨u,_,_,hu,lt,_⟩
    exact (branch_bounds w u hu).1.2 (ro_lt_rows w lt am_refl zero)
  intro m l hm prev step slots A B rep
  have up := roc_next w step
  have lower : rawSlots m H := ⟨fun u hu lt => slots.1 u hu (ro_trans w lt up),slots.2⟩
  rcases prev lower A B rep with yes|no
  · obtain ⟨u,x,y,hu,lt,p,hit⟩ := yes
    exact .inl ⟨u,x,y,hu,ro_trans w lt up,p,hit⟩
  obtain ⟨x,y,xy⟩ := slots.1 m hm up
  have law := branch_relay_literal w ee face sq miss turn A B rep
  rcases (law x y).1 with yes|missed
  · exact .inl ⟨m,x,y,hm,up,xy,yes⟩
  refine .inr ?_
  rintro ⟨u,z,v,hu,lt,h,hit⟩
  rcases branch_cut_successor w hm step hu lt with low|same
  · exact no ⟨u,z,v,hu,low,h,hit⟩
  exact missed ((law x y).2.mpr (slots.2 u m z v x y h xy same A ⟨B,rep,hit⟩))

#print axioms branch_relay_definite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
