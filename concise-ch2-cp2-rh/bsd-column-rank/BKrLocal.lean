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
variable {W w' : X} {α β γ η θ ι κ ξ : X}

/-- At a prime the unit increment and the whole first count use
    a common weight. Their sum costs at most k times that weight. -/
theorem bkr_local_first (w : rw_marked Q e o f M D P)
    (hw : rc_count Q e o W) (uj : IntrinsicSum Q u l j) (jk : Within Q e o j k)
    (yx : IntrinsicSum Q y e x) (wx : am_mul Q e o W x η)
    (wy : am_mul Q e o W y θ) (wu : am_mul Q e o W u ι)
    (lx : am_mul Q e o l η α) (ly : am_mul Q e o l θ β)
    (kw : am_mul Q e o k W γ) (sum : IntrinsicSum Q α ι z)
    (more : IntrinsicSum Q β γ ξ) : Within Q e o z ξ := by
  have rW := cd_axis w hw
  obtain ⟨a,wj,_⟩ := am_total w rW j
  obtain ⟨b,wl,_⟩ := am_total w rW l
  have unit := ag_distrib w yx wy (am_one_right w rW) wx
  have inc := ag_distrib w unit ly (aq_comm w wl (ad_axis w lx)) lx
  have credit := ag_distrib w uj wu wl wj
  have left := az_rotate w inc (an_swap w credit) sum
  exact bds_harmonic_add w (bo_inside w) (be_mono w hw jk wj (aq_comm w kw rW)) left more

/-- At a higher power the signed increment and the current count
    together use at most the preceding count at its own weight. -/
theorem bkr_local_higher (w : rw_marked Q e o f M D P)
    (hW : rc_count Q e o W) (hu : rc_count Q e o u) (ww : Within Q e o q w')
    (pq : am_mul Q e o p W q) (pu : am_mul Q e o p u i)
    (lx : am_mul Q e o l x j) (vj : IntrinsicSum Q v j r)
    (ri : Within Q e o r i) (xy : IntrinsicSum Q x y b)
    (wy : am_mul Q e o W y η) (wb : am_mul Q e o W b θ)
    (wv : am_mul Q e o W v ι) (wu : am_mul Q e o w' u κ)
    (ly : am_mul Q e o l η α) (lb : am_mul Q e o l θ β)
    (sum : IntrinsicSum Q β ι z) (more : IntrinsicSum Q α κ ξ) :
    Within Q e o z ξ := by
  have rW := cd_axis w hW
  have ru := cd_axis w hu
  obtain ⟨a,wx,_⟩ := am_total w rW x
  obtain ⟨c,wj,_⟩ := am_total w rW j
  obtain ⟨d,wi,_⟩ := am_total w rW i
  obtain ⟨t,wr,_⟩ := am_total w rW r
  have qu := am_compose w (aq_comm w pq rW) pu wi
  have cost := be_mono w hu ww (aq_comm w qu ru) (aq_comm w wu ru)
  have inc := ag_distrib w (an_swap w (ag_distrib w xy wx wy wb)) ly
    (packet_commute w wx lx wj) lb
  have left := az_rotate w inc (an_swap w (ag_distrib w vj wv wj wr)) sum
  exact bds_harmonic_add w (bo_inside w) (within_trans w (be_mono w hW ri wr wi) cost) left more

#print axioms bkr_local_first
#print axioms bkr_local_higher
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
