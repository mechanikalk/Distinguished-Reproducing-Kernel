import RHGermEndpoint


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

/-- A hit makes its other endpoint live. Compare the return for
    that endpoint with the very same return retraced in reverse. -/
theorem coupled_symmetry (h : ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) :
    ∀ k t, Q k t → Q t k := by
  intro k t kt
  obtain ⟨_,_,_,_,z,_,_,_,tz,_⟩ := coupled_witness h kt k
  obtain ⟨u,v,_,_,_,all⟩ := h t t
  have test := all Eq Eq (repeat_paired.mpr (sc_refl Q)) t t rfl rfl
  obtain ⟨o,d,b,blank,left,right,_,read⟩ :=
    (test t t t z).mp ⟨tz,.inl am_refl,raw_self⟩
  have bt := coupled_row h (recenter_rev (recenter_join left right))
  exact ((test t t t k).mpr
    ⟨o,d,t,blank,left,recenter_rev left,kt,coupled_reference bt read⟩).1

theorem coupled_reverse (h : ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) :
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine unitrow_reverse_iff.mpr ⟨coupled_symmetry h,recenter_split.mpr ⟨?_,?_⟩⟩
  · intro x y t yt
    obtain ⟨_,_,o,d,_,blank,left,_⟩ := coupled_witness h yt x
    exact ⟨o,d,blank,left⟩
  exact fun _ _ _ => coupled_row h

/-- A name in a live direction is detected or blank. Thus the
    two initial readings in the earlier test can be proved. -/
theorem coupled_named (h : ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) (kt : Q k t)
    (ka : Contact.A Q k a) : RawRead Q k k a a := by
  obtain ⟨_,_,_,_,_,all⟩ := h k a
  obtain ⟨_,_,_,_,left,right,_,read⟩ :=
    (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k a rfl rfl k a k t).mp ⟨kt,ka,raw_self⟩
  exact table_transfer (coupled_reference
    (coupled_row h (recenter_rev (recenter_join left right))) read) raw_self

theorem coupled_extract (h : ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) :
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  have ret := coupled_reverse h
  refine ⟨?_,ret⟩
  intro k x kk
  obtain ⟨u,v,ku,kv,m,all⟩ := h k x
  refine ⟨u,v,coupled_named h kk ku,table_transfer (coupled_named h kk kv) m,?_⟩
  intro H G p i j a ki xj
  have test := all H G p i j ki xj k a k k
  constructor
  · intro cmp
    obtain ⟨_,_,_,_,left,right,_,read⟩ := test.mp ⟨kk,cmp⟩
    exact coupled_reference (coupled_row h (recenter_rev (recenter_join left right))) read
  intro read
  obtain ⟨o,d,_,blank,left,_⟩ := (ret k k k).mp kk
  exact (test.mpr ⟨o,d,k,blank,left,recenter_rev left,kk,read⟩).2

#print axioms coupled_symmetry
#print axioms coupled_reverse
#print axioms coupled_named
#print axioms coupled_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
