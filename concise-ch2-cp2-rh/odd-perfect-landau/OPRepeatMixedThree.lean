import OPRepeatMixedFactor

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

/-- If the removed power y is a power of three, then 3y returns to
    one, so y²m returns to q. The exponent two misses the length
    since the first sum at three is four. -/
theorem op_repeat_mixed_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (full : rpow_at Q e o t j y) (power : DivisorRead Q e o y c b)
    (rb : CountDvd Q e o r b) (je : IntrinsicSum Q j e h) (hh : CountPrime Q e o h)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m x)
    (hq : CountPrime Q e o q) (tq : am_mul Q e o t q v)
    (xv : CongruentCount Q e o r x v)
    (right : OPFreePeriod Q e o h r q) (back : OPFreePeriod Q e o h r m) :
    OPFreePeriod Q e o h r y := by
  have ht := count_prime_three w two three
  have hd := rc_succ (count_one w) two
  have miss : ¬ CountDvd Q e o h d := by
    rintro ⟨l,hl,hl'⟩
    have le := (factor_two w hh.1 hl two hl').resolve_left hh.2.2.1
    have same := am_congr w (am_one_right w (cd_axis w hh.1)) hl' am_refl (am_rev le)
    have yt := rpow_congr w full (rpow_one w (cd_axis w ht.1)) am_refl
      (rc_injective w je two same)
    obtain ⟨i,f',prime,_⟩ := divisor_read_exists w ht.1 ht.2.1
    have bf := (divisor_read_unique w power prime yt).2
    have dd := op_four w two three (divisor_prime w ht prime).2
    exact (count_euclid w hr hd hd dd (cd_move w rb am_refl bf)).elim rd rd
  have hy := (count_read_counts w power.2).1
  obtain ⟨u,_,ty⟩ := cd_mul w ht.1 hy
  have ue := (op_power_hit w ht hr full power ty je).1.mpr (.inr rb)
  obtain ⟨a,ha,yy⟩ := cd_mul w hy hy
  obtain ⟨n,_,yx⟩ := cd_mul w hy (count_mul w hy hm ym)
  obtain ⟨s,_,uq⟩ := cd_mul w (count_mul w ht.1 hy ty) hq.1
  have yv := op_reassociate w (aq_comm w ty (cd_axis w hy)) tq uq
  have ns := residue_mul w hr.1 hr.2.1 (residue_refl w hy hr.1 hr.2.1) xv yx yv
  have sq := residue_mul_right w hr.1 hr.2.1 ue hq.1 uq am_one_left
  obtain ⟨l,p,hl,al,pe⟩ := op_repeat_mixed_factor w hr hh ha hm (am_compose w yy ym yx)
    (residue_trans w hr.1 ns sq) right back
  obtain ⟨i,_,dl⟩ := cd_mul w hd (rpow_count al)
  exact ⟨i,p,fun hi => (count_euclid w hh hd (rpow_count al) dl hi).elim miss hl,
    op_iterated_power w (rpow_succ (rpow_one w (cd_axis w hy)) two yy) al dl,pe⟩

#print axioms op_repeat_mixed_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
