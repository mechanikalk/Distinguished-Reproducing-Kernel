import OPMixedCut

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

/-- The signed comparison bounds m by C+T. At 4u ≤ r the first
    summand satisfies 4uC ≤ rC ≤ r^x ≤ b < 2Y, hence 2uC ≤ Y.
    Remove this contribution from 2Y ≤ 2uC+2uT. -/
theorem op_mixed_small {G Y R C H T L V A B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (hG : rc_count Q e o G) (eg : Smaller Q e o e G) (dg : IntrinsicSum Q d G r)
    (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y i b)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (rx : rpow_at Q e o r x R) (gb : am_mul Q e o g R b)
    (cd : Smaller Q e o c x) (pc : rpow_at Q e o r c C)
    (hH : rc_count Q e o H) (gh : am_mul Q e o G H T)
    (hu : rc_count Q e o u) (uu : IntrinsicSum Q u u L) (ll : IntrinsicSum Q L L V)
    (vr : Within Q e o V r) (hm : rc_count Q e o m) (um : am_mul Q e o u m n)
    (yn : Within Q e o Y n)
    (same : CongruentCount Q e o m C T ∨ ∃ z, IntrinsicSum Q C T z ∧ CountDvd Q e o m z)
    (lr : am_mul Q e o L r A) (ah : am_mul Q e o A H B) : Within Q e o Y B := by
  have one := count_one w
  have hd := rc_succ one two
  have hY := (count_read_counts w scan.2).1
  have hC := op_period_power_count w hr.1 pc
  have hT := count_mul w hG hH gh
  have hL := count_add w hu hu uu
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,ct⟩ := plus C T
  have ms := op_cap_signed w hm hC hT ct (op_orbit_unequal w two hr hG eg dg pc hH gh) same
  obtain ⟨a,ca⟩ := plus c e
  obtain ⟨p,_,rc⟩ := cd_mul w hr.1 hC
  have pr := op_cap_envelope_exp w hr.1 hr.2.1 (rpow_succ pc ca rc) rx (op_many_succ w cd ca)
  have rb := op_isolate_gap w hg ng (op_period_power_count w hr.1 rx) gb
  obtain ⟨y,_,dy⟩ := cd_mul w hd hY
  have dq := op_twice w one hq.2.1 ⟨q,hq.1,am_one_left⟩ hq.2.2.1 two
  obtain ⟨k,hk,_,bk⟩ := op_scan_ceiling w hq full scan one two dq am_one_left dy
  obtain ⟨v,_,vc⟩ := cd_mul w (count_add w hL hL ll) hC
  have vp := op_within_mul w hC vr (aq_comm w vc (cd_axis w hC)) (aq_comm w rc (cd_axis w hC))
  obtain ⟨t,ht,lc⟩ := cd_mul w hL hC
  have ty := op_limit_cancel w hd (roc_live w one two) ht hY
    ((ri_double w two).mpr (ad_right w (an_group w) ll lc lc vc)) dy
    (within_trans w vp (within_trans w pr (within_trans w rb ⟨k,hk,bk⟩)))
  obtain ⟨l,_,lm⟩ := cd_mul w hL hm
  obtain ⟨z,_,ls⟩ := cd_mul w hL (count_add w hC hT ct)
  have yy := (ri_double w two).mp dy
  have yl := op_limit_add w yn yn yy (ad_right w (an_group w) uu um um lm)
  obtain ⟨h,_,lt⟩ := cd_mul w hL hT
  obtain ⟨f',yh⟩ := plus Y h
  have zf := (op_shift w (an_swap w (ag_distrib w ct lc lt ls)) (an_swap w yh)).mpr ty
  have low := (op_shift w yy yh).mp (within_trans w yl (within_trans w (op_within_mul w hL ms lm ls) zf))
  obtain ⟨o',_,rh⟩ := cd_mul w hr.1 hH
  have top := op_within_mul w hH ⟨d,hd,an_swap w dg⟩
    (aq_comm w gh (cd_axis w hH)) (aq_comm w rh (cd_axis w hH))
  exact within_trans w low (op_within_mul w hL top lt (op_reassociate w lr rh ah))

#print axioms op_mixed_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
