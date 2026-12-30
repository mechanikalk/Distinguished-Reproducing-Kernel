import BFCandidates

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Removing the leading factor from r t = d p leaves z t = p.
    An inverse of the live square z is itself a rational square. -/
theorem bf_partner (w : rw_marked Q e o f M D P)
    (prod : am_mul Q e o r t k) (nr : ¬ SameRow Q r o) (rt : ZRational Q e o t)
    (dp : am_mul Q e o d p k) (byD : BFBy Q e o d r) : BFBy Q e o p t := by
  obtain ⟨z,⟨a,ra,aa⟩,dz⟩ := byD
  have rz := zr_mul w ra ra aa
  have nd : ¬ SameRow Q d o := fun h => nr ((am_zero w dz).mpr (.inl h))
  have nz : ¬ SameRow Q z o := fun h => nr ((am_zero w dz).mpr (.inr h))
  have na : ¬ SameRow Q a o := fun h => nz ((am_zero w aa).mpr (.inl h))
  obtain ⟨v,zt,_⟩ := am_total w (zr_axis w rz) t
  obtain ⟨_,dv,_⟩ := am_total w (ad_axis w dp) v
  have pv := (am_cancel w nd dp dv).mpr (am_assoc w dz zt prod dv)
  have tz := aq_comm w (am_move w zt am_refl am_refl (am_rev pv)) (zr_axis w rt)
  obtain ⟨u,_,_,_,zu,_⟩ := am_inverse w (zr_axis w rz) nz
  have re := zr_whole w (.inl (count_one w))
  exact ⟨u,bp_square_distance w ra re na aa zu am_one_left,
    am_compose w tz zu (am_one_right w (zr_axis w rt))⟩

/-- The anchor fixes the sum as well as the product of the two
    distances, with the square witnessed by the slope of its chord. -/
theorem bf_anchor_sum (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h)
    (Wn : IntrinsicSum Q W n o) (xr : IntrinsicSum Q x n r) (zt : IntrinsicSum Q z n t)
    (third : BPThird Q e o n c m o W x z) (rm : ZRational Q e o m) :
    ∃ u v, BPSquare Q e o u ∧ IntrinsicSum Q r t v ∧ IntrinsicSum Q u h v := by
  obtain ⟨l,u,wx,lz,mm⟩ := third.1
  obtain ⟨s,xt⟩ := (an_group w).reversible.toProbeSum.total x t
  obtain ⟨v,rt⟩ := (an_group w).reversible.toProbeSum.total r t
  have lx := ro_back w (an_swap w wx) Wn
  have uj := raq_medial w lx zt lz ((ri_double w two).mp nn) xt
  have jn := ad_right w (an_group w) (an_swap w en) nn am_one_left qn
  exact ⟨u,v,⟨m,rm,mm⟩,rt,az_rotate w uj jn (bp_swap w xr rt xt)⟩

#print axioms bf_partner
#print axioms bf_anchor_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
