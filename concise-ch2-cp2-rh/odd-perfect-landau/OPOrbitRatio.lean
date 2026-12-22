import OPOrbitRatioHeight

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

/-- The squared height is at most r²H², hence at most b times q^(2u).
    Since b is strictly below qY, an exponent j above 2u would put
    that same product strictly below Y². -/
theorem op_orbit_ratio {Y C H T U' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y l b)
    (rx : rpow_at Q e o r x b) (cd : Smaller Q e o c x) (pc : rpow_at Q e o r c C)
    (rb : Within Q e o d x) (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (hu : rpow_at Q e o h u H) (qu : IntrinsicSum Q u u U') (gh : am_mul Q e o g H T)
    (cy : IntrinsicSum Q C T s) (ys : Within Q e o Y s) : Within Q e o j U' := by
  have hU := count_add w (rpow_count hu) (rpow_count hu) qu
  refine (op_bound w (rpow_count full) hU).resolve_right fun uj => ?_
  obtain ⟨hY,_,hb⟩ := count_read_counts w scan.2
  have hH := op_period_power_count w hh hu
  obtain ⟨a,ha,rh⟩ := cd_mul w hr.1 hH
  have ya := op_orbit_ratio_height w two hr hq hg eg dg full scan rx cd pc hH gh cy ys rh
  obtain ⟨v,_,yy⟩ := cd_mul w hY hY
  obtain ⟨z,_,aa⟩ := cd_mul w ha ha
  have vz := op_mul_limits w ha hY ya ya yy aa
  obtain ⟨i,_,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨p,hp,sq⟩ := cd_mul w hH hH
  have ip := aq_quad w rh rh rr sq aa
  have ib := op_cap_envelope_exp w hr.1 hr.2.1
    (rpow_succ (rpow_one w (cd_axis w hr.1)) two rr) rx rb
  obtain ⟨m,_,qm,_⟩ := rpow_total w (cd_axis w hq.1) hU
  have pm := op_pow_base w hh (rpow_add w hu hu qu sq) qm ⟨e,count_one w,he⟩
  have hm := op_period_power_count w hq.1 qm
  obtain ⟨n,_,bm⟩ := cd_mul w hb hm
  have zn := op_mul_limits w hb hp ib pm ip bm
  obtain ⟨t,ht,qy⟩ := cd_mul w hq.1 hY
  obtain ⟨g',_,hb'⟩ := cd_mul w hh hb
  have nh : ¬ SameRow Q h o := fun ho =>
    hq.2.2.1 (am_rev ((rc_add_zero w ho).mp (an_swap w he)))
  have bt := pairing_below w (op_geometric w hq full scan he qy hb')
    (op_isolate_gap w hh nh hb hb')
  obtain ⟨z',_,tm⟩ := cd_mul w ht hm
  have step := op_growth_three_scale w hm (op_pow_live w hq.2.1 qm) bt
    (aq_comm w bm (cd_axis w hm)) (aq_comm w tm (cd_axis w hm))
  obtain ⟨k,uk⟩ := (an_group w).reversible.toProbeSum.total U' e
  obtain ⟨x',_,qx⟩ := cd_mul w hq.1 hm
  have xy := op_cap_envelope_exp w hq.1 hq.2.1 (rpow_succ qm uk qx) full (op_many_succ w uj uk)
  have yx := op_reassociate w (aq_comm w qy (cd_axis w hY)) qx tm
  exact read_no_back w step (within_trans w (op_within_mul w hY xy yx yy) (within_trans w vz zn))

#print axioms op_orbit_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
