import BWyPay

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
variable {W w' : X} {α β γ δ η θ ι κ ξ : X}

/-- The unit removed at the first power supplies the l term and
    the entire first credit at the same weight W. -/
theorem bcd_local_first (w : rw_marked Q e o f M D P)
    (hw : rc_count Q e o W) (uj : IntrinsicSum Q u l j) (jk : Within Q e o j k)
    (yx : IntrinsicSum Q y e x) (wx : am_mul Q e o W x η)
    (wy : am_mul Q e o W y θ) (wu : am_mul Q e o W u ι)
    (kx : am_mul Q e o k η α) (ky : am_mul Q e o k θ β)
    (lw : am_mul Q e o l W γ) (sum : IntrinsicSum Q β γ δ)
    (more : IntrinsicSum Q δ ι z) : Within Q e o z α := by
  have rw' := cd_axis w hw
  obtain ⟨a,wj,_⟩ := am_total w rw' j
  obtain ⟨b,wk,_⟩ := am_total w rw' k
  have unit := ag_distrib w yx wy (am_one_right w rw') wx
  have right := ag_distrib w unit ky (aq_comm w wk (ad_axis w kx)) kx
  have credit := ag_distrib w uj wu (aq_comm w lw rw') wj
  have left := az_rotate w sum (an_swap w credit) more
  exact bds_harmonic_add w (bo_inside w) (be_mono w hw jk wj wk) left right

/-- At a higher power, multiplying v ≤ k x + p u by its weight W
    charges at most w' u to the predecessor since p W ≤ w'. -/
theorem bcd_local_higher (w : rw_marked Q e o f M D P)
    (hW : rc_count Q e o W) (hu : rc_count Q e o u) (ww : Within Q e o q w')
    (pq : am_mul Q e o p W q) (pu : am_mul Q e o p u i)
    (kx : am_mul Q e o k x j) (ji : IntrinsicSum Q j i r)
    (vr : Within Q e o v r) (xy : IntrinsicSum Q x y b)
    (wy : am_mul Q e o W y η) (wb : am_mul Q e o W b θ)
    (wv : am_mul Q e o W v ι) (wu : am_mul Q e o w' u κ)
    (ky : am_mul Q e o k η α) (kb : am_mul Q e o k θ β)
    (sum : IntrinsicSum Q α ι z) (more : IntrinsicSum Q β κ ξ) :
    Within Q e o z ξ := by
  have rW := cd_axis w hW
  have ru := cd_axis w hu
  obtain ⟨a,wx,_⟩ := am_total w rW x
  obtain ⟨c,wj,_⟩ := am_total w rW j
  obtain ⟨d,wi,_⟩ := am_total w rW i
  obtain ⟨t,wr,_⟩ := am_total w rW r
  have qu := am_compose w (aq_comm w pq rW) pu wi
  have cost := be_mono w hu ww (aq_comm w qu ru) (aq_comm w wu ru)
  obtain ⟨s,cu⟩ := (an_group w).reversible.toProbeSum.total c κ
  have upper := bds_harmonic_add w (bo_inside w) cost (ag_distrib w ji wj wi wr) cu
  have use' := within_trans w (be_mono w hW vr wv wr) upper
  have ac := ag_distrib w (an_swap w (ag_distrib w xy wx wy wb)) ky
    (packet_commute w wx kx wj) kb
  exact bds_harmonic_add w (bo_inside w) use' sum (az_rotate w ac cu more)

#print axioms bcd_local_first
#print axioms bcd_local_higher
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
