import OPNonaPairGap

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

/-- If p meets both factors then it meets 2q + 1. Subtract its
    multiple by q from two readings, leaving q + 2. Doubling this
    last count and removing 2q + 1 would leave three. -/
theorem op_nona_pair_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (pt : ¬ SameRow Q p t)
    (hq : rc_count Q e o q) (qq : am_mul Q e o q q x)
    (qm : IntrinsicSum Q q e m) (xm : IntrinsicSum Q x m z)
    (pz : CountDvd Q e o p z) (qg : IntrinsicSum Q q g y)
    (ym : IntrinsicSum Q y m v) (pg : CountDvd Q e o p g) :
    ¬ CountDvd Q e o p v := by
  intro pv
  have ht := count_prime_three w two three
  have hm := rc_succ hq qm
  have group := (an_group w).reversible.toProbeSum
  obtain ⟨u,qu⟩ := group.total q m
  have hu := count_add w hq hm qu
  have ug := bezout_translate w qg (an_swap w qu) (an_swap w ym)
  have pu := cd_diff w hp.1 hu pg pv (an_swap w ug)
  obtain ⟨a,_,qa⟩ := cd_mul w hq hm
  obtain ⟨r,_,qr⟩ := cd_mul w hq hu
  have pr := cd_trans w pu ⟨q,hq,aq_comm w qr (cd_axis w hu)⟩
  have xq := ag_distrib w qm qq (am_one_right w (cd_axis w hq)) qa
  have xa := ag_distrib w qu qq qa qr
  have ae := bezout_translate w qm xq xm
  obtain ⟨n,me⟩ := group.total m e
  obtain ⟨l,zz⟩ := group.total z z
  have rn := raq_medial w xm ae xa me zz
  have pn := cd_diff w hp.1 (rc_succ hm me) pr (cd_add w pz pz zz) rn
  obtain ⟨k,nn⟩ := group.total n n
  have ut := raq_medial w (az_rotate w qm two me) me qu three nn
  exact op_distinct_free w ht hp (fun tp => pt (am_rev tp))
    (cd_diff w hp.1 ht.1 pu (cd_add w pn pn nn) ut)

#print axioms op_nona_pair_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
