import RHActReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Exactly two input relations, distinguished intrinsically by
    the ordered constant cells, return the same entire action.
    Matching either one of the two patterns suffices. -/
theorem act_return (h : Concise.ContactInput.datum Q) :
    let flat (F : X → X → X → X → Prop) (x y : X) := ∀ p q z, F x y p z ↔ F x y q z
    let side (R : X → X → Prop) := Equivalent R (flat (CellAction Q (CalFirst (Contact.Agree Q)))) ∨
      Equivalent R (flat (CellAction Q (CalSecond (Contact.Agree Q))))
    ¬ Equivalent (flat (CellAction Q (CalFirst (Contact.Agree Q)))) (flat (CellAction Q (CalSecond (Contact.Agree Q)))) ∧
    side Q ∧ ∀ R : X → X → Prop,
    (side R ↔ Concise.ContactInput.datum R ∧
      (Equivalent (flat (CellAction Q (CalFirst (Contact.Agree Q)))) (flat (CellAction R (CalFirst (Contact.Agree R)))) ∨
      Equivalent (flat (CellAction Q (CalSecond (Contact.Agree Q)))) (flat (CellAction R (CalSecond (Contact.Agree R)))))) ∧
    (side R ↔ Concise.ContactInput.datum R ∧
      (∀ x y p z,
    (CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ CellAction R (CalFirst (Contact.Agree R)) x y p z) ∧
    (CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔ CellAction R (CalSecond (Contact.Agree R)) x y p z))) := by
  intro flat side
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨c,b⟩ := act_flat s
  refine ⟨fun same => (hs_face_order s).1
      ((c e e).mpr ((same e e).mpr ((b e e).mp (hs_face_order s).2))),
    ((hs_input_faces s).mp s).imp
      (fun a x y => (a x y).trans (c x y))
      (fun a x y => (a x y).trans (b x y)),?_⟩
  intro R
  have decode (r : side R) : Equivalent R (Links K) ∨ Equivalent R (Links L) :=
    r.imp (fun a x y => (a x y).trans (c x y).symm)
      (fun a x y => (a x y).trans (b x y).symm)
  constructor
  · constructor
    · intro r
      obtain ⟨t,_,d⟩ := hs_exact_decode s pin R (decode r)
      exact ⟨d,(act_pattern s t).mpr r⟩
    rintro ⟨d,shared⟩
    obtain ⟨_,_,_,t,_⟩ := hs_exact_criterion.mp d
    exact (act_pattern s t).mp shared
  constructor
  · intro r
    exact ⟨(hs_exact_decode s pin R (decode r)).2.2,act_presentation s (decode r)⟩
  rintro ⟨d,same⟩
  obtain ⟨_,_,_,t,_⟩ := hs_exact_criterion.mp d
  apply (act_pattern s t).mp
  left
  intro x y
  exact ⟨fun a p q z => (same x y p z).1.symm.trans
      ((a p q z).trans (same x y q z).1),
    fun a p q z => (same x y p z).1.trans
      ((a p q z).trans (same x y q z).1.symm)⟩

#print axioms act_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
