import RHSharedClosure
import RHSelfProjection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Normalize a live point against a live reference in its direction.
    One path is requested. Its output is its own starting mark.
    The comparison stays in its own direction. Its target must
    contact k. Its membership in A_k follows later. -/
def Normalizes (Q : X → X → Prop) :=
  ∀ k x, Contact.A Q k x → (∃ t, Q k t) → (∃ t, Q x t) →
    ∃ a v, Contact.A Q a v ∧ Q k v ∧ KeepsShared Q a v ∧ ContactPath Q a v x a

/-- Propagate a known row across a single shared contact. Only
    forward transmission is used, including for the second slot. -/
theorem normalize_pin (sym : ∀ x y, Q x y → Q y x) (m : Transmits Q H G)
    (ei : H e i) (ia : Contact.Row Q i a) (xu : H x u)
    (h : SharedContact Q e a x v) : Contact.Row Q u v := by
  obtain ⟨xv,t,s,et,xt,ts,ha,hv⟩ := h
  obtain ⟨b,tb⟩ := m.2.1 t
  have sb := ge_touch (frame_direction.mp ((m.2.2.2.1 tb).1 s (local_incidence ts)))
    (sym _ _ ha) (sym _ _ ((ia b).mp (m.2.2.2.2 ei tb et)))
  have vu := (m.2.2.1 xu).1 v (local_incidence xv)
  exact ge_touch (frame_direction.mp (local_incidence vu))
    ((rw_column sym sb).mpr (m.2.2.2.2 xu tb xt)) hv

/-- Read the shared test from the other end. -/
theorem normalize_flip (h : SharedContact Q e a x v) (ea : Contact.A Q e a) :
    SharedContact Q x v e a := by
  obtain ⟨_,t,s,et,xt,ts,as',vs⟩ := h
  exact ⟨ea,t,s,xt,et,ts,vs,as'⟩

/-- The missing second use of the same comparison is forced.
    Read both shared contacts backwards from the specified output. -/
theorem normalize_second (sym : ∀ x y, Q x y → Q y x)
    (p : KeepsShared Q a v) (xa : ContactPath Q a v x a)
    (av : Contact.A Q a v) (xt : Q x t) : ContactPath Q a v a v := by
  have m := shared_send sym p
  obtain ⟨u,au⟩ := m.1 a
  rcases xa.2 with ⟨z,_⟩|⟨b,c,l,r⟩
  · exact (z t xt).elim
  obtain ⟨j,bj⟩ := m.1 b
  have jc := normalize_pin sym m xa (fun _ => Iff.rfl) bj (normalize_flip r l.1)
  exact inward_name au (normalize_pin sym m bj jc au (normalize_flip l av))

/-- If an input has a live endpoint on its own direction, any
    normalization there has that endpoint as the second output. -/
theorem normalize_loop (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) (ex : Contact.A Q e x) (xt : Q x t) :
    ∃ a v, Contact.Row Q v e ∧ KeepsShared Q a v ∧ ContactPath Q a v x a ∧ ContactPath Q a v a e := by
  obtain ⟨a,v,av,hit,h,xa⟩ := p e x ex ⟨e,loop⟩ ⟨t,xt⟩
  have step := normalize_second sym h xa av xt
  have ev := (step.1 e).mp ((xa.1 e).mp ex)
  have ve := ge_touch (frame_direction.mp (local_incidence ev)) (sym _ _ hit) loop
  exact ⟨a,v,ve,h,xa,inward_name step ve⟩

#print axioms Normalizes
#print axioms normalize_pin
#print axioms normalize_flip
#print axioms normalize_second
#print axioms normalize_loop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
