import RHAxisReadOpposite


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

/-- The two simpler tests are also necessary. This step works
    before the construction of any solution or marked frame. -/
theorem axisread_necessary (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x, Q k k → Contact.A Q k x → RawRead Q k k x x) ∧
    ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u := by
  have joint := unitrow_joint.mp h
  have own (k x : X) (kk : Q k k) (kx : Contact.A Q k x) : RawRead Q k k x x := by
    obtain ⟨_,_,_,_,all⟩ := h.1 k x kk
    have read := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x x rfl rfl).mp ⟨kx,raw_self⟩
    exact table_transfer read raw_self
  refine ⟨own,?_⟩
  intro k x kk
  obtain ⟨u,v,l,r,all⟩ := h.1 k x kk
  obtain ⟨a,read⟩ := unitrow_read joint kk x
  have vu := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x a rfl rfl).mp ⟨read.1,read.2.1⟩
  exact ⟨u,v,l.1,r.2.1,fun H G p i j ki xj =>
    raw_chain ((all H G p i j a ki xj).mpr vu).2 (raw_flip vu.2.1)⟩

theorem axisread_back (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) := by
  obtain ⟨own,cyc⟩ := axisread_necessary h
  obtain ⟨sym,ret⟩ := unitrow_reverse_iff.mp h.2
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,zero,l⟩ := (recenter_split.mp ret).1 x k t kt
    exact ⟨o,d,k,zero,l,recenter_rev l,sym _ _ kt,
      fun kk => ⟨fun kx => (own k x kk kx).2.2,cyc k x kk⟩⟩
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (ret x k t).mpr ⟨o,d,z,zero,l,r,sym _ _ tz⟩

theorem axisread_iff :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ↔
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  ⟨axisread_extract,axisread_back⟩

#print axioms axisread_necessary
#print axioms axisread_back
#print axioms axisread_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
