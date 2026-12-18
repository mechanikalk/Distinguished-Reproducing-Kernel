import RHShearInvariance
import RHShearCriterion
import RHBareReturn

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


/-- Transfer the frame alone. No kernel or comparison of powers
    needs to be transported in the proof of the local condition. -/
theorem shear_transfer (w : rw_marked Q e o f M D P)
    (side : Equivalent Q R ∨ Equivalent (po_flip Q o) R) :
    ∃ N, rw_marked R e o f N D P := by
  rcases side with d|d
  · exact ⟨_,au_marked d w⟩
  exact ⟨_,au_marked d (hs_flip_marked w)⟩

/-- The unchanged formal input supplies the joint test at one
    cell, with exact names on the chosen axis. -/
theorem shear_input (h : Concise.ContactInput.datum Q) :
    let T := ContactLevel Q
    let S (x y : X) := ∃ b n, Origin T b ∧ IntrinsicSum T y n b ∧ T x n
    (Equivalent Q T ∨ Equivalent Q S) ∧ (¬ ∃ i, S i i) ∧
    ∃ e, DistinctAxis T e ∧ (∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    ∃ R f, hs_perp_motion T R ∧ R f e ∧
    ∀ z, ContactArea T e f e z ↔
      ∀ u v k l i j, ContactColumn T e f u i → ContactColumn T e f v j →
        ∃ t, ContactMinor T u v k l z t ∧ ContactMinor T i j k l e t := by
  intro T S
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  obtain ⟨loop,side⟩ := bare_level w
  obtain ⟨_,v⟩ := shear_transfer w side
  refine ⟨?_,?_,e,fun {_ _} a b => bare_change w pin side a b,shear_supply v loop⟩
  · rcases side with d|d
    · exact .inl d
    exact .inr (fun x y => ((an_flip w).2.1 x y).symm.trans
      (bare_opposite (hs_flip_marked w) d x y))
  rintro ⟨i,b,n,blank,sum,edge⟩
  exact shear_sign v loop b i n blank sum edge

/-- Conversely the same local test recovers the original datum.
    The absent diagonal alone supplies the alternative in shear_direction. -/
theorem shear_datum :
    let T := ContactLevel Q
    let S (x y : X) := ∃ b n, Origin T b ∧ IntrinsicSum T y n b ∧ T x n
    Concise.ContactInput.datum Q ↔
    (Equivalent Q T ∨ Equivalent Q S) ∧ (¬ ∃ i, S i i) ∧
    ∃ e, DistinctAxis T e ∧ (∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    ∃ R f, hs_perp_motion T R ∧ R f e ∧
    ∀ z, ContactArea T e f e z ↔
      ∀ u v k l i j, ContactColumn T e f u i → ContactColumn T e f v j →
        ∃ t, ContactMinor T u v k l z t ∧ ContactMinor T i j k l e t := by
  intro T S
  refine ⟨shear_input,?_⟩
  rintro ⟨either,off,e,pin,joint⟩
  have test := shear_direction joint (.inr (fun b n u z nu edge => off ⟨n,b,u,z,nu,edge⟩))
  obtain ⟨o,f,M,D,P,w⟩ := contact_chart test
  have side : Equivalent T Q ∨ Equivalent (po_flip T o) Q :=
    either.imp (fun d => d.reverse)
      (fun d x y => (bare_opposite w (fun _ _ => Iff.rfl) x y).trans (d x y).symm)
  obtain ⟨_,v⟩ := shear_transfer w side
  exact op_prior.mp (rw_comparison.mpr ⟨e,⟨o,f,_,D,P,v⟩,
    fun {_ _} a b => bare_change w pin side a b⟩)

/-- Requiring that the two distinct presentations return to the
    very same level is equivalent to testing the opposite diagonal. -/
theorem shear_return :
    let T := ContactLevel Q
    let S (x y : X) := ∃ b n, Origin T b ∧ IntrinsicSum T y n b ∧ T x n
    Concise.ContactInput.datum Q ↔
    (Equivalent Q T ∨ Equivalent Q S) ∧ ¬ Equivalent T S ∧
    Equivalent (ContactLevel S) T ∧
    ∃ e, DistinctAxis T e ∧ (∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    ∃ R f, hs_perp_motion T R ∧ R f e ∧
    ∀ z, ContactArea T e f e z ↔
      ∀ u v k l i j, ContactColumn T e f u i → ContactColumn T e f v j →
        ∃ t, ContactMinor T u v k l z t ∧ ContactMinor T i j k l e t := by
  intro T S
  apply shear_datum.trans
  constructor
  · rintro ⟨either,off,e,pin,joint⟩
    have test := shear_direction joint (.inr (fun b n u z nu edge => off ⟨n,b,u,z,nu,edge⟩))
    obtain ⟨o,_,_,_,_,w⟩ := contact_chart test
    have flip : Equivalent (po_flip T o) S := bare_opposite w (fun _ _ => Iff.rfl)
    refine ⟨either,fun eq => off ⟨e,(eq e e).mp test.2.1⟩,?_,e,pin,joint⟩
    intro x y
    apply Iff.trans _ ((bare_opposite (hs_flip_marked w) flip x y).symm.trans
      ((an_flip w).2.1 x y))
    exact ⟨fun h => (h.resolve_left (fun a => off a.1)).2,fun h => .inr ⟨off,h⟩⟩
  rintro ⟨either,diff,same,rest⟩
  refine ⟨either,?_,rest⟩
  intro hit
  exact diff (fun x y => (same x y).symm.trans
    ⟨fun h => (h.resolve_right (fun a => a.1 hit)).2,fun h => .inl ⟨hit,h⟩⟩)

#print axioms shear_transfer
#print axioms shear_input
#print axioms shear_datum
#print axioms shear_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
