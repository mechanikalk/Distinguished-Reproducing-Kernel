import OPNineGapBack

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

/-- At base three the scan gives 2v = i + G. The positive odd
    multiple G of A differs from A by the two opposite returns. -/
theorem op_nine_gap_scan (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (rt : SameRow Q r t) (nj : ¬ SameRow Q j e)
    (ta : am_mul Q e o t a m) (dv : am_mul Q e o d v n) : Within Q e o m n := by
  have hd := rc_succ (count_one w) two
  have nv : ¬ SameRow Q v o := fun vo => ov (cd_zero w hd vo)
  have oj : ¬ CountDvd Q e o d j := fun dj => ov (cd_trans w dj div)
  have de := (ag_rows w am_refl am_refl (am_rev rt)).mp three
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨x,_,db⟩ := cd_mul w hd hb
  obtain ⟨y,_,ra⟩ := cd_mul w hr.1 ha
  have xe := op_geometric w hr pow power de ra db
  obtain ⟨i,hi,ji⟩ := div
  have iv := divisor_within w hi nv ⟨j,hj,aq_comm w ji (cd_axis w hi)⟩
  have vn : Smaller Q e o v n := ⟨v,hv,nv,(ri_double w two).mp dv⟩
  obtain ⟨g,hg,_,ig⟩ := (op_bound w (count_mul w hd hv dv) hi).resolve_left
    (fun ni => read_no_back w vn (within_trans w ni iv))
  have ag := op_seven_scan w hr ha hp pj pe hv qv az hd db ra xe dv hi ji hg ig
  have og : ¬ CountDvd Q e o d g := fun dg => ov (cd_trans w
    (cd_diff w hd hi dg ⟨v,hv,dv⟩ (an_swap w ig)) ⟨j,hj,aq_comm w ji (cd_axis w hi)⟩)
  have ga := op_donor_unequal w two hr odd pow power ob hj oj
    ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩ nj hi ji hd de dv ig
  exact within_trans w (op_odd_multiple w two three ha og ag ga ta) ⟨i,hi,an_swap w ig⟩

/-- If A divides v, a nonunit j cannot be three and v cannot
    be exactly A, since the base misses its own sum. -/
theorem op_nine_gap_free (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e L)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hj : rc_count Q e o j) (jb : CountDvd Q e o j b)
    (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v) (av : CountDvd Q e o a v)
    (rt : SameRow Q r t) (nj : ¬ SameRow Q j e) (ta : am_mul Q e o t a m) :
    Within Q e o L j ∧ Within Q e o m v := by
  have ha := (count_read_counts w power.2).1
  have one := count_one w
  have free : ¬ CountDvd Q e o r e := by
    rintro ⟨i,hi,ri⟩
    exact hr.2.2.1 (factor_one w hr.1 hi ri).1
  have rb := (op_chain_product w hr pow free (am_one_right w (cd_axis w ha))
    power (readings_unit w).1 power).1
  have diff : ¬ SameRow Q v a := fun va =>
    nj (op_pure_unit w hr pow hj (cd_move w div am_refl va) (fun hit => rb (cd_trans w hit jb)))
  have oj : ¬ CountDvd Q e o d j := fun dj => ov (cd_trans w dj div)
  obtain ⟨g,hg,tg⟩ := op_odd_multiple w two three one oj ⟨j,hj,am_one_left⟩
    nj (am_one_right w (cd_axis w (rc_succ (rc_succ one two) three)))
  have ng : ¬ SameRow Q g o := fun go' =>
    rb (cd_move w jb (am_rev (am_trans rt ((rc_add_zero w go').mp tg))) am_refl)
  obtain ⟨i,hi,ie⟩ := (rc_cases hg).resolve_left ng
  exact ⟨⟨i,hi,bezout_translate w (an_swap w ie) four tg⟩,
    op_odd_multiple w two three ha ov av diff ta⟩

#print axioms op_nine_gap_scan
#print axioms op_nine_gap_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
