import OPDecaLimitOdd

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

/-- An even multiplier above ten has odd half, since four misses
    the multiplier. Its half must therefore reach seven. -/
theorem op_deca_limit_even {F S R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S) (fourteen : am_mul Q e o d S R)
    (df : am_mul Q e o d F b) (low : Smaller Q e o b v)
    (miss : ¬ CountDvd Q e o l v) (even : CountDvd Q e o d v) : Within Q e o R v := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hF := rc_succ (rc_succ ht four) five
  obtain ⟨x,hx,dx⟩ := even
  have fx := (op_bound w hx hF).resolve_left fun xf =>
    read_no_back w low (op_within_mul w hd xf dx df)
  obtain ⟨i,six⟩ := (an_group w).reversible.toProbeSum.total t t
  obtain ⟨a,ha,ia⟩ := op_many_succ w fx (bezout_translate w three (az_rotate w four two five) six)
  have na : ¬ SameRow Q a o := by
    intro ao
    have ix := (rc_add_zero w ao).mp ia
    have dt := am_move w ((ri_double w two).mpr six) am_refl am_refl ix
    exact miss ⟨t,ht,am_compose w (op_four w two three four) dt dx⟩
  have ix : Smaller Q e o i x := ⟨a,ha,na,ia⟩
  exact op_within_mul w hd (op_many_succ w ix (bezout_translate w four six seven)) fourteen dx

/-- Every common multiplier of a nonunit full power reaches fourteen. -/
theorem op_deca_multiplier {F N S R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (seven : IntrinsicSum Q t l S) (fourteen : am_mul Q e o d S R)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Within Q e o R v := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  have high := op_nona_multiplier w two three four five tt read odd perfect hp pow pa base am free hv av
  obtain ⟨b,_,df⟩ := cd_mul w hd hF
  rcases cd_decide w hd hv with even|ov
  · obtain ⟨E,_,dl⟩ := cd_mul w hd hl
    have nb := bezout_translate w two (op_nona_eight w two three four tt dl)
      (ag_distrib w five dl (am_one_right w (cd_axis w hd)) df)
    obtain ⟨x,hx,bx⟩ := op_many_succ w high nb
    have nx : ¬ SameRow Q x o := by
      intro xo
      have bv := (rc_add_zero w xo).mp bx
      have ba := am_move w (aq_comm w av (cd_axis w hv)) (am_rev bv) am_refl am_refl
      exact op_deca_ten w two three four five ((ri_double w two).mp df)
        read odd perfect hp pow pa base am free ba
    have miss := (op_multiplier_five w two three four five read odd perfect hp pow base am free hv av).2
    exact op_deca_limit_even w two three four five seven fourteen df ⟨x,hx,nx,bx⟩ miss even
  have td := az_rotate w four two five
  have fd := bezout_translate w ((ri_double w two).mp (op_four w two three four)) td seven
  obtain ⟨y,_,tf⟩ := cd_mul w ht hF
  have br := ag_distrib w fd df (op_four w two three four) fourteen
  have by' := ad_right w (an_group w) three df am_one_left tf
  have ry := (op_shift w br by').mpr (show Within Q e o l F from ⟨e,count_one w,five⟩)
  have miss := op_span_not_prime w two three four five read odd perfect hp pow base am free av
  exact within_trans w ry (op_deca_limit_odd w two three td tt tf hv high ov miss)

#print axioms op_deca_limit_even
#print axioms op_deca_multiplier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
