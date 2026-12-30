import BQCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c x y z : X}

/-- Opposite signs give the full sum of the two magnitudes. Equal
    signs give a gap bounded by one of them. -/
theorem bq_box_diff (w : rw_marked Q e o f M D P)
    (left : Box Q e o x a) (right : Box Q e o y b)
    (zy : IntrinsicSum Q z y x) (ab : IntrinsicSum Q a b c) :
    Box Q e o z c := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨m,hm,⟨i,hi,mi⟩,sx⟩ := left
  obtain ⟨n,hn,⟨j,hj,nj⟩,sy⟩ := right
  obtain ⟨t,mn⟩ := grp.reversible.toProbeSum.total m n
  obtain ⟨d,ij⟩ := grp.reversible.toProbeSum.total i j
  have ht := count_add w hm hn mn
  have tc : Within Q e o t c := ⟨d,count_add w hi hj ij,bp_grid w mi nj ab mn ij⟩
  have gap {r s : X} (hr : rc_count Q e o r) (hs : rc_count Q e o s)
      (rs : IntrinsicSum Q r s t) (rz : IntrinsicSum Q r z s) : Box Q e o z c := by
    obtain ⟨u,hu,ru|su⟩ := rc_distance w hr hs
    · exact ⟨u,hu,within_trans w ⟨r,hr,an_swap w ru⟩
        (within_trans w ⟨r,hr,an_swap w rs⟩ tc),.inl (grp.cancel rz ru am_refl)⟩
    exact ⟨u,hu,within_trans w ⟨s,hs,an_swap w su⟩ (within_trans w ⟨s,hs,rs⟩ tc),
      .inr (an_swap w (az_difference w rz (zero s).2 su))⟩
  rcases sx with xm|mx
  · rcases sy with yn|ny
    · exact gap hn hm (an_swap w mn) ((ag_rows w yn am_refl xm).mp (an_swap w zy))
    have zm := (ag_rows w am_refl am_refl xm).mp zy
    exact ⟨t,ht,tc,.inl (grp.single (defect_assoc w zm (an_swap w ny) (zero z).2) mn)⟩
  rcases sy with yn|ny
  · have nz := (ag_rows w yn am_refl am_refl).mp (an_swap w zy)
    exact ⟨t,ht,tc,.inr (defect_assoc w mn nz mx)⟩
  exact gap hm hn mn (az_difference w (an_swap w mx) (an_swap w ny) (an_swap w zy))

#print axioms bq_box_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
