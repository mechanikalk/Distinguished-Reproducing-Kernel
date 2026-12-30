import BZReturn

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
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}


/-- Vary both rows of the area comparison, retaining their
    distance product. No zero, field point or orbit in this test. -/
def BRScan (Q : X → X → Prop) (e o n k u : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (s a b x r m : X) : Prop :=
  ZRational Q e o m ∧ ∃ y t v R, ZRational Q e o y ∧ IntrinsicSum Q y n t ∧
    ¬ SameRow Q x y ∧ am_mul Q e o r t k ∧ BMFit Q e o C s a b x y r t v ∧
    am_mul Q e o u v R ∧ am_mul Q e o m m R

/-- The distance product already supplies a common quotient for
    the unshifted traces. Subtract the two measured fits. -/
theorem br_pair (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (xr : IntrinsicSum Q x n r) (yt : IntrinsicSum Q y n t)
    (ne : ¬ SameRow Q x y) (rt : am_mul Q e o r t k)
    (seq : HVSequence Q e o i p C) (rs : Aligned Q e s)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o)
    (fit : BMFit Q e o C s a b x y r t v) :
    BSDOrderOne Q o C s ∧ ¬ SameRow Q v o ∧
      ∃ T, BPTrace Q e o K L i p x T ∧ am_mul Q e o r v T := by
  have grp := an_group w
  have prime := count_prime_three w two (an_swap w en)
  have nk := aq_live w qj prime.2.1 (aq_live w nn (ri_two_live w two) (ri_two_live w two))
  have nr := fun ro => nk ((am_zero w rt).mpr (.inl ro))
  have nt := fun to' => nk ((am_zero w rt).mpr (.inr to'))
  obtain ⟨A,B,first,second,rv,tv⟩ := fit
  obtain ⟨h,qh⟩ := grp.reversible.toProbeSum.total q s
  obtain ⟨E,ah,read⟩ := bm_shift w kc lc hi hp pn seq en rs ra na qh first
  obtain ⟨F,bh,read'⟩ := bm_shift w kc lc hi hp pn seq en rs rb nb qh second
  obtain ⟨z,sum⟩ := grp.reversible.toProbeSum.total r t
  obtain ⟨g,lg⟩ := grp.reversible.onto l z
  have aq := cd_axis w prime.1
  have ag := az_diff_axis w (an_sum_axis w aq aq qq) (an_sum_axis w (ad_axis w rv) (ad_axis w tv) sum) lg
  obtain ⟨U,rg,_⟩ := am_total w (ad_axis w rv) g
  obtain ⟨V,tg,_⟩ := am_total w (ad_axis w tv) g
  have left := (bz_trace w kc lc hi hp pn two en nn qj qq rx xr nr ag rg rt sum).mpr (an_swap w lg)
  have right := (bz_trace w kc lc hi hp pn two en nn qj qq ry yt nt ag tg
    (aq_comm w rt (ad_axis w tv)) (an_swap w sum)).mpr (an_swap w lg)
  obtain ⟨_,_,all⟩ := bp_read w kc lc hi hp pn two en rx
  obtain ⟨_,_,other⟩ := bp_read w kc lc hi hp pn two en ry
  have ue := am_trans (all U left).1 (am_rev (all E read).1)
  have vf := am_trans (other V right).1 (am_rev (other F read').1)
  have diff := fun eq => ne (grp.cancel (an_swap w xr) (an_swap w yt) eq)
  obtain ⟨ho,vg⟩ := bm_cancel w diff rv tv (am_move w rg am_refl am_refl ue)
    (am_move w tg am_refl am_refl vf) ah bh
  have zero := (bm_zero w hi hp pn seq en rs).mpr ((ag_rows w am_refl am_refl ho).mp qh)
  have rv' := am_move w rg am_refl (am_rev vg) am_refl
  exact ⟨zero,fun vo => (all U left).2.2.2 ((am_zero w rv').mpr (.inr vo)),U,left,rv'⟩

#print axioms BRScan
#print axioms br_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
