import OPIsolateSmall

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

/-- Read n=am, s=bt and hb+1=pa with h=p−1. Multiplication by
    h sends un to a(uh)m and sends vs, after adding vt, to a(vp)t.
    Thus the original gap g supplies a multiple hg+vt of a. -/
theorem op_isolate_factor_gap {U V R Z T : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (power : DivisorRead Q e o a i b) (hm : rc_count Q e o m) (ht : rc_count Q e o t)
    (am : am_mul Q e o a m n) (bt : am_mul Q e o b t s)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (un : am_mul Q e o u n r) (vs : am_mul Q e o v s z)
    (hg : rc_count Q e o g) (rg : IntrinsicSum Q r g z)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e p)
    (uh : am_mul Q e o u h U) (vp : am_mul Q e o v p V)
    (um : am_mul Q e o U m R) (vt' : am_mul Q e o V t Z)
    (hj : am_mul Q e o h g j) (vt : am_mul Q e o v t T)
    (jt : IntrinsicSum Q j T y) :
    ∃ G, rc_count Q e o G ∧ IntrinsicSum Q R G Z ∧ am_mul Q e o a G y := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  have hR := count_mul w (count_mul w hu hh uh) hm um
  have hZ := count_mul w (count_mul w hv hp.1 vp) ht vt'
  have hT := count_mul w hv ht vt
  have hy := count_add w (count_mul w hh hg hj) hT jt
  obtain ⟨A,hr,_⟩ := am_total w (cd_axis w hh) r
  have Un := am_compose w (aq_comm w uh (cd_axis w hh)) un hr
  have aR := aq_comm w (am_compose w um (aq_comm w am (cd_axis w hm)) Un) (cd_axis w ha)
  obtain ⟨B,hB,hb'⟩ := cd_mul w hh hb
  obtain ⟨P',hP,pa⟩ := cd_mul w hp.1 ha
  have plus := op_geometric w hp pow power he pa hb'
  obtain ⟨D',_,Bt⟩ := cd_mul w hB hT
  obtain ⟨F,_,Pt⟩ := cd_mul w hP hT
  have bT := aq_comm w (am_compose w vt (aq_comm w bt (cd_axis w ht)) vs) (cd_axis w hb)
  have hz := op_reassociate w hb' bT Bt
  have pT := op_reassociate w (aq_comm w vp (cd_axis w hp.1)) vt vt'
  have aZ := op_reassociate w (aq_comm w pa (cd_axis w ha)) pT Pt
  have step := az_rotate w (ag_distrib w rg hr hj hz) jt
    (ad_right w (an_group w) plus Bt am_one_left Pt)
  obtain ⟨G,hG,RG⟩ := op_limit_cancel w ha power.1 hR hZ aR aZ ⟨y,hy,step⟩
  obtain ⟨J,_,aG⟩ := cd_mul w ha hG
  exact ⟨G,hG,RG,am_move w aG am_refl am_refl ((an_group w).cancel
    (ag_distrib w RG aR aG aZ) step am_refl)⟩

#print axioms op_isolate_factor_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
