import OPDoubleSpecialProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If j is one modulo four and the reading at s^j divides twice
    a power of an odd prime p, then j is one. Otherwise the two
    factors at the half length must both contain p, forcing the
    same middle power to agree with both signs of the unit. -/
theorem op_double_special (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l)
    (hs : CountPrime Q e o s) (os : ¬ CountDvd Q e o d s)
    (je : CongruentCount Q e o l j e) (pow : rpow_at Q e o s j y)
    (power : DivisorRead Q e o y c b) (hp : CountPrime Q e o p)
    (odd : ¬ CountDvd Q e o d p) (pk : rpow_at Q e o p k a)
    (aa : IntrinsicSum Q a a n) (bn : CountDvd Q e o b n) : SameRow Q j e := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
  obtain ⟨r,m,hr,lr,me⟩ := (count_class_quotient w hl (roc_live w ht four) one el).mp je
  obtain ⟨i,rr,ii⟩ := count_class_double w two three four hr lr
  rcases hs_row_cases w i o with io|ni
  · have mo := am_trans (am_rev ((rc_add_zero w io).mp ii)) io
    exact am_rev ((rc_add_zero w mo).mp (an_swap w me))
  have hi := count_add w hr hr rr
  have di : CountDvd Q e o d i := ⟨r,hr,(ri_double w two).mpr rr⟩
  have free : ¬ CountDvd Q e o p d := by
    rintro ⟨v,hv,pv⟩
    have ve := (factor_two w hp.1 hv two pv).resolve_left hp.2.2.1
    have dp := am_congr w pv (am_one_right w (cd_axis w hp.1)) am_refl ve
    exact odd (cd_move w (cd_self w hd) am_refl dp)
  obtain ⟨x,_,shortPow,_⟩ := rpow_total w (cd_axis w hs.1) hi
  have tally := (multiplicity_power w hs shortPow s).1 am_refl
  obtain ⟨hx,nx⟩ := tally_input w tally
  obtain ⟨h,u,shortRead,_,hu,_⟩ := divisor_read_exists w hx nx
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,iv⟩ := plus i e
  obtain ⟨z,hz,sx⟩ := cd_mul w hs.1 hx
  obtain ⟨g,ze⟩ := plus z e
  have hg := rc_succ hz ze
  have ug := op_double_special_product w hs shortPow shortRead pow power iv
    (az_rotate w ii iv me) sx ze
  have ue : ¬ SameRow Q u e := by
    intro eq
    have left := divisor_within w hs.1 nx ((multiplicity_support w hs tally).mpr ni)
    obtain ⟨q,hq,sq⟩ := within_trans w left (op_sum_bound w shortRead)
    have parts := count_partition w hs.1 hq ((ag_rows w am_refl am_refl eq).mp sq)
    exact hs.2.2.1 (parts.resolve_left (fun pair => hs.2.1 pair.1)).1
  have ud : ¬ SameRow Q u d := fun eq =>
    (op_power_parity w two hs os shortPow shortRead).mp
      (cd_move w (cd_self w hd) am_refl (am_rev eq)) di
  have pu := op_double_special_hit w two hp free pk aa hu ue ud (cd_trans w ⟨g,hg,ug⟩ bn)
  have ge : ¬ SameRow Q g e := fun eq =>
    aq_live w sx hs.2.1 nx (rc_injective w ze
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  have gd : ¬ SameRow Q g d := fun eq => hs.2.2.1
    (factor_one w hs.1 hx (am_move w sx am_refl am_refl (rc_injective w ze two eq))).1
  have pg := op_double_special_hit w two hp free pk aa hg ge gd
    (cd_trans w ⟨u,hu,aq_comm w ug (cd_axis w hg)⟩ bn)
  have ret := (op_power_hit w hs hp shortPow shortRead sx iv).1.mpr (.inr pu)
  exact (free (residue_dvd_transport w hp.1
    (residue_add_right w hp.1 hp.2.1 ret one ze two) pg)).elim

#print axioms op_double_special
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
