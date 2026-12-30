import BPzReturn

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
variable {A B C E F H T U V W Y Z : X}

/-- If b = a + 1 ≤ p = r + 1, then p a ≤ r b. -/
theorem bmc_gain_step (w : rw_marked Q e o f M D P)
    (rp : IntrinsicSum Q r e p) (ab : IntrinsicSum Q a e b)
    (bp : Within Q e o b p) (pa : am_mul Q e o p a x) (rb : am_mul Q e o r b y) :
    Within Q e o x y := by
  have grp := an_group w
  obtain ⟨z,pb,_⟩ := am_total w (ad_axis w pa) b
  obtain ⟨t,xb⟩ := grp.reversible.toProbeSum.total x b
  have xp := ag_distrib w ab pa (am_one_right w (ad_axis w pa)) pb
  exact be_skip w xb (ad_right w grp rp rb am_one_left pb)
    (bds_harmonic_add w (bo_inside w) bp xb xp)

/-- The excess W in u ≥ v + W suffices if 2 r W ≥ v.
    The exact square change is W times the sum of the two endpoints. -/
theorem bmc_gain_square (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rp : IntrinsicSum Q r e p)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (hW : rc_count Q e o W) (vW : IntrinsicSum Q v W F) (Fu : Within Q e o F u)
    (rW : am_mul Q e o r W d) (dd : IntrinsicSum Q d d E) (vE : Within Q e o v E)
    (uu : am_mul Q e o u u x) (vv : am_mul Q e o v v y)
    (rx : am_mul Q e o r x m) (py : am_mul Q e o p y t) : Within Q e o t m := by
  have grp := an_group w
  have hF := count_add w hv hW vW
  have hd := count_mul w hr hW rW
  obtain ⟨s,vF⟩ := grp.reversible.toProbeSum.total v F
  obtain ⟨z,_,FF⟩ := cd_mul w hF hF
  obtain ⟨n,hn,Ws⟩ := cd_mul w hW (count_add w hv hF vF)
  have yn := bp_square_gap w vv FF vF vW Ws
  obtain ⟨a,_,ry⟩ := cd_mul w hr (count_mul w hv hv vv)
  obtain ⟨b,_,rn⟩ := cd_mul w hr hn
  obtain ⟨c,_,rz⟩ := cd_mul w hr (count_mul w hF hF FF)
  obtain ⟨A,_,dv⟩ := cd_mul w hd hv
  obtain ⟨B,_,dF⟩ := cd_mul w hd hF
  obtain ⟨T,_,Et⟩ := cd_mul w (count_add w hd hd dd) hv
  have yT := be_mono w hv vE vv (aq_comm w Et (cd_axis w hv))
  have Tb := bds_harmonic_add w (bo_inside w) (be_mono w hd ⟨W,hW,vW⟩ dv dF)
    (ad_right w grp dd dv dv Et) (ag_distrib w vF dv dF (am_compose w rW Ws rn))
  have tc := bds_harmonic_add w (bo_inside w) (within_trans w yT Tb)
    (ad_right w grp rp ry am_one_left py) (ag_distrib w yn ry rn rz)
  exact within_trans w tc (be_mono w hr (be_both w hF hu Fu FF uu) rz rx)

#print axioms bmc_gain_step
#print axioms bmc_gain_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
