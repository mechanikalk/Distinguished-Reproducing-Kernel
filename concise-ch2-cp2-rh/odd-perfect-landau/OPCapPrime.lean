import OPCapAdjacent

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


/-- If C agrees up to sign with (g(q−1))^u modulo Y=qR
    and C is at most half of Y, a large q would force g^u | C.
    The bound is independent of the exponent of q. -/
theorem op_cap_prime {R Y J B G H S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (jr : rpow_at Q e o q j R) (qr : am_mul Q e o q R Y)
    (hg : rc_count Q e o g) (gh : am_mul Q e o g h G)
    (gu : rpow_at Q e o g u B) (du : rpow_at Q e o d u J)
    (hu : rpow_at Q e o G u H) (bj : am_mul Q e o B J S)
    (hc : rc_count Q e o c) (cc : IntrinsicSum Q c c i) (iy : Within Q e o i Y)
    (miss : ¬ CountDvd Q e o B c)
    (same : CongruentCount Q e o Y c H ∨ ∃ z, IntrinsicSum Q c H z ∧ CountDvd Q e o Y z)
    (ss : IntrinsicSum Q S S z) : Within Q e o q z := by
  have hd := rc_succ (count_one w) two
  have hr := op_period_power_count w hq.1 jr
  have nr := op_pow_live w hq.2.1 jr
  have hy := count_mul w hq.1 hr qr
  have ny := aq_live w qr hq.2.1 nr
  have hb := op_period_power_count w hg gu
  have hj := op_period_power_count w hd du
  have hs := count_mul w hb hj bj
  refine (op_bound w hq.1 (count_add w hs hs ss)).resolve_right fun zq => miss ?_
  obtain ⟨K,_,hk,_⟩ := rpow_total w (cd_axis w hh) (rpow_count du)
  obtain ⟨a,b,t,ha,hb',jt,at',bt,s,ks,sa⟩ := op_cap_fold w two hq he jr qr du hk
  obtain ⟨A,hA,ba⟩ := cd_mul w hb ha
  obtain ⟨D',hD,bb⟩ := cd_mul w hb hb'
  have hs' := count_add w (op_period_power_count w hh hk) hb' ks
  obtain ⟨r,_,br⟩ := cd_mul w hb hs'
  have bk := (rpow_product w gh gu hk).mp hu
  have same' := residue_mul_right w hy ny sa hb (aq_comm w br (cd_axis w hs'))
    (aq_comm w ba (cd_axis w ha))
  obtain ⟨m,_,bm⟩ := cd_mul w hb (count_mul w hj hr jt)
  have sm := am_compose w bj jt bm
  obtain ⟨l,_,zr⟩ := cd_mul w (count_add w hs hs ss) hr
  have ly := op_growth_three_scale w hr nr zq (aq_comm w zr (cd_axis w hr))
    (aq_comm w qr (cd_axis w hr))
  exact op_cap_signs w hy ny hb hc hA hD cc iy (ad_right w (an_group w) ss sm sm zr)
    ly (op_within_mul w hb at' ba bm) (op_within_mul w hb bt bb bm) ⟨a,ha,ba⟩ ⟨b,hb',bb⟩
    (ag_distrib w ks bk bb br) same' same

#print axioms op_cap_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
