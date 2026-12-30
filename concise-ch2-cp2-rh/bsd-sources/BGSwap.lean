import BPContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n a b d g h j l m t u v x z R : X}

/-- The common residual z gives h² = 2a + u². Multiplying h + u = m
    first by h and then by m yields b = a + 2um. -/
theorem bg_swap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (ea : IntrinsicSum Q e a x)
    (xx : IntrinsicSum Q x x l) (lz : IntrinsicSum Q l z v)
    (hh : am_mul Q e o h h v) (zt : IntrinsicSum Q z n t) (uu : am_mul Q e o u u t)
    (hu : IntrinsicSum Q h u m) (mm : am_mul Q e o m m R)
    (ab : IntrinsicSum Q a b R) (um : am_mul Q e o u m d) :
    ∃ g, IntrinsicSum Q d d g ∧ IntrinsicSum Q a g b := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨A,aa⟩ := add a a
  have An := bp_grid w (an_swap w ea) (an_swap w ea) xx aa two
  have At := az_rotate w An (an_swap w zt) lz
  obtain ⟨_,uh,_⟩ := am_total w (ad_axis w uu) h
  obtain ⟨_,hm,_⟩ := am_total w (ad_axis w hh) m
  have left := ag_distrib w (an_swap w hu) uu uh um
  have right := ag_distrib w hu hh (aq_comm w uh (ad_axis w hh)) hm
  have Ad := az_rotate w At left right
  obtain ⟨g,dd⟩ := add d d
  have Ag := az_rotate w Ad dd (ad_right w grp hu hm um mm)
  obtain ⟨_,ag⟩ := add a g
  have eq := grp.cancel (az_rotate w aa ag Ag) ab am_refl
  exact ⟨g,dd,(ag_rows w am_refl am_refl eq).mp ag⟩

/-- Reversing the comparison cancels the two doubled products.
    Uniqueness of the half and the live common factor force opposite signs. -/
theorem bg_flip (w : rw_marked Q e o f M D P)
    (nm : ¬ SameRow Q m o) (um : am_mul Q e o u m d) (vm : am_mul Q e o v m l)
    (dd : IntrinsicSum Q d d g) (ll : IntrinsicSum Q l l j)
    (ag : IntrinsicSum Q a g b) (bj : IntrinsicSum Q b j a) : IntrinsicSum Q u v o := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,gj⟩ := add g j
  have blank := grp.cancel (az_rotate w ag gj bj) (zero a).2 am_refl
  obtain ⟨p,uv⟩ := add u v
  obtain ⟨_,pm,_⟩ := am_total w (an_sum_axis w (ad_axis w um) (ad_axis w vm) uv) m
  have dl := ad_right w grp uv um vm pm
  have prod := ri_half_unique w (bp_grid w dd ll gj dl dl) (zero o).1 blank
  exact (ag_rows w am_refl am_refl (((am_zero w pm).mp prod).resolve_right nm)).mp uv

#print axioms bg_swap
#print axioms bg_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
