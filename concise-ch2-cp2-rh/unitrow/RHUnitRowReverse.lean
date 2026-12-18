import RHUnitRowSupply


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

/-- A reported entry has a preimage in the opposite order.
    Applying this observation twice ensures a blank-ended link
    at the original first endpoint. Returning on its reverse
    proves symmetry. No unit or reading law is used. -/
theorem unitrow_reverse (ret : ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨_,_,z,_,_,_,zx⟩ := (ret x y x).mp xy
  obtain ⟨o,a,_,zero,left,_⟩ := (ret x x z).mp zx
  exact (ret x x y).mpr ⟨o,a,x,zero,left,recenter_rev left,xy⟩

theorem unitrow_reverse_iff :
    (∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ x y, Q x y → Q y x) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · intro ret
    have sym := unitrow_reverse ret
    exact ⟨sym,fun x y t => (Iff.intro (sym y t) (sym t y)).trans (ret x y t)⟩
  rintro ⟨sym,ret⟩ x y t
  exact (Iff.intro (sym t y) (sym y t)).trans (ret x y t)

/-- The reading comparison needs no extra check of the
    transposed contact at any transported pair. -/
theorem unitrow_joint :
    ((∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · rintro ⟨back,ret⟩
    obtain ⟨sym,plain⟩ := unitrow_reverse_iff.mp ret
    refine ⟨?_,plain⟩
    intro k x kk
    obtain ⟨u,v,l,r,all⟩ := back k x kk
    refine ⟨u,v,l,r,?_⟩
    intro H G p i j ki xj
    exact ⟨(Iff.intro (sym j i) (sym i j)).trans (p.2.2 ki xj).symm,
      fun a => all H G p i j a ki xj⟩
  intro h
  refine ⟨?_,unitrow_reverse_iff.mpr ⟨unitrow_symmetry h,h.2⟩⟩
  intro k x kk
  obtain ⟨u,v,l,r,all⟩ := h.1 k x kk
  exact ⟨u,v,l,r,fun H G p i j a ki xj => (all H G p i j ki xj).2 a⟩

theorem unitrow_expand (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  unitrow_supply (unitrow_joint.mp h)

/-- Reversing the contact and restricting readings to unit rows
    changes none of the admissible relations, including the empty one. -/
theorem unitrow_equiv :
    ((∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,unitrow_expand⟩
  rintro ⟨back,ret⟩
  have sym : ∀ x y, Q x y → Q y x := by
    intro x y xy
    obtain ⟨e,ee⟩ := recenter_mark ret xy
    exact (self_return_iff.mp (table_cells (recenter_at ⟨back,ret⟩ ee).1)).1 x y xy
  refine ⟨?_,unitrow_reverse_iff.mpr ⟨sym,ret⟩⟩
  intro k x kk
  obtain ⟨u,v,l,r,_,all⟩ := back k k x ⟨k,kk⟩
  exact ⟨u,v,l,r,all⟩

#print axioms unitrow_reverse
#print axioms unitrow_reverse_iff
#print axioms unitrow_joint
#print axioms unitrow_expand
#print axioms unitrow_equiv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
