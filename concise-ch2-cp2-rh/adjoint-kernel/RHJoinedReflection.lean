import RHJoinedDistance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Let y = 1-x*. Then x-y = H is fixed, and x+y = 1+J
    where J = x-x* is skew. All identities use comparison rows. -/
theorem joined_parts (w : rw_marked Q e o f M D P)
    (xa : am_star Q e o x a) (ay : IntrinsicSum Q a y e)
    (yh : IntrinsicSum Q y H x) (aj : IntrinsicSum Q a J x) (xy : IntrinsicSum Q x y W) :
    am_star Q e o H H ∧ (∃ j, am_star Q e o J j ∧ IntrinsicSum Q J j o) ∧
    IntrinsicSum Q e J W ∧ (SameRow Q H o ↔ Critical Q e o x) := by
  have group := an_group w
  have ax := am_star_rev w xa
  obtain ⟨_,au⟩ := group.reversible.toProbeSum.total a x
  have eh := defect_assoc w ay yh au
  have sh := ro_difference w am_star_one (ap_star_add w ax xa au (an_swap w au)) eh
  have ej := defect_assoc w (an_swap w ay) aj (an_swap w xy)
  obtain ⟨j,jj,_⟩ := group.inverse J
  have jx := ro_back w aj jj
  have sj := (am_star_total w (az_diff_axis w (am_star_axis w ax) (am_star_axis w xa) aj))
  obtain ⟨k,_,jk,_⟩ := sj
  obtain ⟨_,xk⟩ := group.reversible.toProbeSum.total x k
  have same := am_star_congr w (ap_star_add w ax jk aj xk) xa am_refl
  have kj := group.cancel xk jx same
  refine ⟨sh,⟨j,am_star_move w jk am_refl kj,jj⟩,ej,?_,?_⟩
  · intro ho
    have yx := (rc_add_zero w ho).mp yh
    exact ⟨a,xa,an_swap w ((ag_rows w am_refl yx am_refl).mp ay)⟩
  rintro ⟨b,xb,xb'⟩
  have ax' := (ag_rows w (am_star_congr w xb xa am_refl) am_refl am_refl).mp (an_swap w xb')
  have yx := group.cancel ay ax' am_refl
  exact group.cancel yh (group.reversible.toProbeSum.zero (ra_origin w) y).2 (am_rev yx)

/-- The skew contribution cannot cancel the unit, even when J=0.
    In fact the squared norm of the sum is 1 + N(J). -/
theorem joined_skew_norm (w : rw_marked Q e o f M D P)
    (sj : ∃ j, am_star Q e o J j ∧ IntrinsicSum Q J j o)
    (ej : IntrinsicSum Q e J W) :
    ∃ r u, NormAt Q e o J r ∧ NormAt Q e o W u ∧
      IntrinsicSum Q e r u ∧ ro_positive Q e o u ∧ ¬ SameRow Q W o := by
  obtain ⟨j,jstar,neg⟩ := sj
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have rw := an_sum_axis w am_unit (am_star_axis w jstar) ej
  obtain ⟨r,mul,_⟩ := am_total w (am_star_axis w jstar) j
  obtain ⟨k,ek⟩ := add e j
  obtain ⟨u,wk,_⟩ := am_total w rw k
  obtain ⟨_,wj,_⟩ := am_total w rw j
  have wn : NormAt Q e o W u := ⟨k,ap_star_add w am_star_one jstar ej ek,wk⟩
  have er := defect_assoc w (ro_back w ej neg) (ad_right w group ej am_one_left mul wj)
    (ag_distrib w ek (am_one_right w rw) wj wk)
  have pu := ro_rise w (rr_norm w jstar mul) (ro_unit w) (an_swap w er)
  exact ⟨r,u,⟨j,jstar,mul⟩,wn,er,pu,fun zero => pu.2 ((norm_zero w wn).mpr zero)⟩

#print axioms joined_parts
#print axioms joined_skew_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
