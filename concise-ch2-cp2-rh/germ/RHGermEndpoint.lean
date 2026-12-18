import RHUnitRowClosure


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Change the reference without changing the reading. Pull the
    second argument back along G. No symmetry has been used. -/
theorem coupled_reference (kz : Contact.Row Q k z) (read : RawRead Q k x y a) :
    RawRead Q z x y a := by
  refine ⟨?_,raw_chain read.2.1 ?_,read.2.2⟩
  · rcases read.1 with row|disjoint
    · exact .inl (am_trans row kz)
    exact .inr (fun ⟨t,zt,at'⟩ => disjoint ⟨t,(kz t).mpr zt,at'⟩)
  intro H G p i j ki zj
  obtain ⟨s,sa⟩ := p.2.1.2.1 a
  exact (p.2.2 ki sa).symm.trans ((kz s).trans (p.2.2 zj sa))

/-- The identity change at a contact must return a reading and
    another contact at one and the same endpoint. -/
theorem coupled_witness (h : ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) (kt : Q k t) (r : X) :
    ∃ u v o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
      Q t z ∧ RawRead Q z v u k := by
  obtain ⟨u,v,_,_,_,all⟩ := h k k
  exact ⟨u,v,(all Eq Eq (repeat_paired.mpr (sc_refl Q)) k k rfl rfl k k r t).mp
    ⟨kt,.inl am_refl,raw_self⟩⟩

/-- Only the entering link has to change to test a second endpoint. -/
theorem coupled_entry (h : ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) (link : PairLink Q r k r z)
    (kt : Q k t) : Q z t := by
  obtain ⟨u,v,_,_,_,all⟩ := h k k
  have test := all Eq Eq (repeat_paired.mpr (sc_refl Q)) k k rfl rfl
  obtain ⟨o,d,b,blank,left,right,hit,read⟩ :=
    (test k k r t).mp ⟨kt,.inl am_refl,raw_self⟩
  exact ((test z k r t).mpr
    ⟨o,d,b,blank,recenter_join (recenter_rev link) left,right,hit,read⟩).1

theorem coupled_row (h : ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) (link : PairLink Q r k r z) :
    Contact.Row Q k z :=
  fun _ => ⟨coupled_entry h link,coupled_entry h (recenter_rev link)⟩

#print axioms coupled_reference
#print axioms coupled_witness
#print axioms coupled_entry
#print axioms coupled_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
