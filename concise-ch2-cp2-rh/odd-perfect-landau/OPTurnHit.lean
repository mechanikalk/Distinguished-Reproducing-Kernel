import OPDoubleOrder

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

/-- A power of the unit class stays in that class. -/
theorem op_unit_power (w : rw_marked Q e o f M D P) (hq : CountPrime Q e o q)
    (xe : CongruentCount Q e o q x e) (pow : rpow_at Q e o x k b) :
    CongruentCount Q e o q b e := by
  refine rpow_induct pow (fun _ z => CongruentCount Q e o q z e) ?_ ?_
  · intro _ _ _ ze
    exact residue_symm (residue_of_row w hq.1 hq.2.1 (count_one w) (am_rev ze))
  intro _ _ _ _ _ prev _ step
  exact residue_mul w hq.1 hq.2.1 xe prev step am_one_left

/-- When q is an odd prime hit at p²+1, a whole power of p contributes
    q to its divisor sum exactly at lengths divisible by four. -/
theorem op_turn_hit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (dd : am_mul Q e o d d l) (hp : CountPrime Q e o p)
    (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (pp : am_mul Q e o p p x) (xe : IntrinsicSum Q x e u) (qu : CountDvd Q e o q u)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) : CountDvd Q e o q b ↔ CountDvd Q e o l j := by
  have hx := count_mul w hp.1 hp.1 pp
  obtain ⟨z,_,pa⟩ := cd_mul w hp.1 (count_read_counts w power.2).1
  have test := (op_power_hit w hp hq pow power pa ke).1
  have pj := rpow_succ pow ke pa
  constructor
  · intro qb
    exact op_double_order w two hq odd hp pp xe qu pj (test.mpr (.inr qb)) dd
  rintro ⟨t,ht,lt⟩
  obtain ⟨v,_,xx⟩ := cd_mul w hx hx
  have ve := op_negate_mul w hq hx hx xe xe qu qu xx
  have hd := rc_succ (count_one w) two
  obtain ⟨i,hi,dt⟩ := cd_mul w hd ht
  obtain ⟨g,_,dg⟩ := cd_mul w hd hi
  have di := am_move w dg am_refl am_refl (am_rev (am_assoc w dd dt lt dg))
  have ii := ad_right w (an_group w) two am_one_left am_one_left di
  have tt := ad_right w (an_group w) two am_one_left am_one_left dt
  obtain ⟨r,_,pi',_⟩ := rpow_total w (cd_axis w hp.1) hi
  have xi := (rpow_product w pp pi' pi').mpr ((rpow_add_iff w pi' pi' ii).mp pj)
  obtain ⟨s,_,xt,_⟩ := rpow_total w (cd_axis w hx) ht
  have vt := (rpow_product w xx xt xt).mpr ((rpow_add_iff w xt xt tt).mp xi)
  have ze := op_unit_power w hq ve vt
  apply (test.mp ze).resolve_left
  intro pe
  have ud := residue_add_right w hq.1 hq.2.1
    (residue_mul w hq.1 hq.2.1 pe pe pp am_one_left) (count_one w) xe two
  obtain ⟨r,hr,qr⟩ := residue_dvd_transport w hq.1 ud qu
  have re := (factor_two w hq.1 hr two qr).resolve_left hq.2.2.1
  have dq := am_congr w qr (am_one_right w (cd_axis w hq.1)) am_refl re
  exact odd (cd_move w (cd_self w (rc_succ (count_one w) two)) am_refl dq)

/-- Such a shared odd prime forces four to divide the power sum
    itself, and therefore also the total at full multiplicity. -/
theorem op_turn_four (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (pp : am_mul Q e o p p x) (xe : IntrinsicSum Q x e u) (qu : CountDvd Q e o q u)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (qb : CountDvd Q e o q b) : CountDvd Q e o l b := by
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have dd := op_four w two three four
  have lj := (op_turn_hit w two dd hp hq odd pp xe qu pow power ke).mp qb
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have dj := cd_trans w (show CountDvd Q e o d l from ⟨d,hd,dd⟩) lj
  have ok : ¬ CountDvd Q e o d k := by
    intro dk
    obtain ⟨r,hr,dr⟩ := cd_diff w hd (count_one w) dk dj ke
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hr dr).1)
  have db := (op_power_parity w two hp op' pow power).mpr ok
  apply (cd_decide w hl (count_read_counts w power.2).2.2).resolve_right
  intro miss
  have pe := (op_both_classes w two three four hp op' pow power db miss).1
  have bj := op_power_residue w hp pow power hl (roc_live w ht four) pe ke
  exact miss (residue_dvd_transport w hl (residue_symm bj) lj)

#print axioms op_unit_power
#print axioms op_turn_hit
#print axioms op_turn_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
