import OPNineGapScan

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
variable {F L N U : X}

/-- For the base three and a nonunit cofactor, four copies of
    3A fit in jv. In the returning case 3A ≤ 2v and 8 ≤ j.
    Otherwise 3A ≤ v and 4 ≤ j. Retain eleven copies of A. -/
theorem op_nine_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e L) (five : IntrinsicSum Q t d F)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (jv : am_mul Q e o j v u) (rt : SameRow Q r t) (nj : ¬ SameRow Q j e)
    (tt : am_mul Q e o t t N) (eleven : IntrinsicSum Q N d U)
    (ua : am_mul Q e o U a c) : Within Q e o c u := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have ha := (count_read_counts w power.2).1
  obtain ⟨x,hx,ta⟩ := cd_mul w ht ha
  obtain ⟨y,_,lx⟩ := cd_mul w hl hx
  obtain ⟨s,_,lt⟩ := cd_mul w hl ht
  have nt := ad_right w (an_group w) four tt am_one_left lt
  have us : Within Q e o U s := ⟨e,one,bezout_translate w three eleven nt⟩
  refine op_target_bound w ha us ua (am_compose w lt ta lx) ?_
  rcases cd_decide w hr.1 (rc_succ hp.1 pe) with rq|miss
  · obtain ⟨n,_,ld⟩ := cd_mul w hl hd
    obtain ⟨m,_,dv⟩ := cd_mul w hd hv
    have oj : ¬ CountDvd Q e o d j := fun dj => ov (cd_trans w dj div)
    have bound := op_nine_gap_back w two three four five hr odd pow power ob hp hj pj pe rq rt oj tt ld
    have low := op_nine_gap_scan w two three hr odd pow power ob hp hj pj hv ov div pe qv az rt nj ta dv
    obtain ⟨i,_,lm⟩ := cd_mul w hl (count_mul w hd hv dv)
    have vi := aq_comm w (am_compose w ld dv lm) (cd_axis w hv)
    exact within_trans w (op_within_mul w hl low lx lm)
      (op_within_mul w hv bound vi (aq_comm w jv (cd_axis w hv)))
  have av := op_power_cancel w hr pow (rc_succ hp.1 pe) hv miss qv az
  have jb : CountDvd Q e o j b := ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩
  obtain ⟨lj,xv⟩ := op_nine_gap_free w two three four hr pow power hj jb ov div av rt nj ta
  exact op_mul_limits w hj hx lj xv lx jv

#print axioms op_nine_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
