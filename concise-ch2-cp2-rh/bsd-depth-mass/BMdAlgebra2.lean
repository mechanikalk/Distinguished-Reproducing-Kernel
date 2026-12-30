import BPyReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {U U' Y Y' V V' W : X}

/-- Scale the two shorter comparisons by q and c using the same
    second-side readings. The lower comparison on V then bounds
    the sum p(qU' + cY') by bqV. -/
theorem bmd_algebra_transfer (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hb : rc_count Q e o b)
    (hq : rc_count Q e o q) (hc : rc_count Q e o c)
    (hU' : rc_count Q e o U') (hY' : rc_count Q e o Y')
    (hV' : rc_count Q e o V') (hW : rc_count Q e o W)
    (su : ∃ r s, am_mul Q e o p U' r ∧ am_mul Q e o b V' s ∧ Within Q e o r s)
    (sy : ∃ r s, am_mul Q e o p Y' r ∧ am_mul Q e o b W s ∧ Within Q e o r s)
    (qu' : am_mul Q e o q U' s) (cy' : am_mul Q e o c Y' t)
    (st : IntrinsicSum Q s t x) (px : am_mul Q e o p x i)
    (qv' : am_mul Q e o q V' n) (cw : am_mul Q e o c W m)
    (nm : IntrinsicSum Q n m g) (gy : Within Q e o g y) (by' : am_mul Q e o b y z) :
    Within Q e o i z := by
  obtain ⟨_,_,pu,bv,uv⟩ := su
  obtain ⟨_,_,py,bw,yw⟩ := sy
  obtain ⟨a,_,ps⟩ := cd_mul w hp (count_mul w hq hU' qu')
  obtain ⟨u,_,pt⟩ := cd_mul w hp (count_mul w hc hY' cy')
  have hn := count_mul w hq hV' qv'
  have hm := count_mul w hc hW cw
  obtain ⟨j,_,bn⟩ := cd_mul w hb hn
  obtain ⟨k,_,bm⟩ := cd_mul w hb hm
  obtain ⟨l,_,bg⟩ := cd_mul w hb (count_add w hn hm nm)
  have aj := be_mono w hq uv (packet_commute w pu qu' ps) (packet_commute w bv qv' bn)
  have uk := be_mono w hc yw (packet_commute w py cy' pt) (packet_commute w bw cw bm)
  exact within_trans w (bds_harmonic_add w aj uk (ag_distrib w st ps pt px)
    (ag_distrib w nm bn bm bg)) (be_mono w hb gy bg by')

#print axioms bmd_algebra_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
