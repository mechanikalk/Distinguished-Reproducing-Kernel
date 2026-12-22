import OPSpanMiss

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

/-- For every full power, a prime multiplier would be larger
    than two, so the half-length argument excludes it. -/
theorem op_span_not_prime {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (av : am_mul Q e o a v u) : ¬ CountPrime Q e o v := by
  intro hv
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hF := rc_succ (rc_succ ht four) five
  have fv := (op_multiplier_five w two three four five read odd perfect hp pow base am free hv.1 av).1
  have df : Smaller Q e o d F := ⟨t,ht,roc_live w hd three,an_swap w (az_rotate w four two five)⟩
  have dv := (op_bound w hv.1 hd).resolve_left fun vd => read_no_back w df (within_trans w fv vd)
  have vd := fixed_small_nonmultiple w hv.1 hv.2.1 hd nd dv
  have miss : ¬ CountDvd Q e o d v := by
    rintro ⟨x,hx,dx⟩
    have de : ¬ SameRow Q d e := fun eq => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
    have xe := (hv.2.2.2 d x hd hx dx).resolve_left de
    exact vd (cd_move w (cd_self w hd) (am_rev (am_congr w dx
      (am_one_right w (cd_axis w hd)) am_refl xe)) am_refl)
  exact op_span_miss w two three four five hv vd miss read odd perfect hp pow base am free
    (aq_comm w av (cd_axis w hv.1))

/-- The multiplier is the gcd read directly from the complement.
    It has a prime divisor with a nonunit complementary factor. -/
theorem op_span_composite {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (mm : IntrinsicSum Q m m z) :
    ∃ v q r, CountGCD Q e o z u v ∧ am_mul Q e o a v u ∧ Smaller Q e o N v ∧
      (¬ CountPrime Q e o v) ∧ CountPrime Q e o q ∧ rc_count Q e o r ∧
      (¬ SameRow Q r o) ∧ (¬ SameRow Q r e) ∧ am_mul Q e o q r v := by
  have hm := (count_read_counts w base.2).1
  have miss := ((op_missing_double w two hp pow hm mm am pa free).mp odd).2
  obtain ⟨v,_,_,gcd,av,_⟩ := (op_completion w hp pow base am read mm miss).mp perfect
  have np := op_span_not_prime w two three four five read odd perfect hp pow base am free av
  have high := op_nona_multiplier w two three four five tt read odd perfect hp pow pa base am free gcd.1 av
  have nu := (divisor_prefix_live w hm base.2 base.1).2
  have nv : ¬ SameRow Q v o := fun vo => nu ((am_zero w av).mpr (.inr vo))
  have ne : ¬ SameRow Q v e := by
    intro ve
    have ht := count_prime_three w two three
    have tn := divisor_within w ht.1 (aq_live w tt ht.2.1 ht.2.1) ⟨t,ht.1,tt⟩
    obtain ⟨g,hg,_,ng⟩ := high
    obtain ⟨b,hb,tb⟩ := within_trans w tn ⟨g,hg,ng⟩
    exact ht.2.2.1 ((count_partition w ht.1 hb ((ag_rows w am_refl am_refl ve).mp tb)).resolve_left
      (fun h => ht.2.1 h.1)).1
  obtain ⟨q,hq,r,hr,qr⟩ := count_prime_factor w gcd.1 nv ne
  refine ⟨v,q,r,gcd,av,high,np,hq,hr,fun ro => nv ((am_zero w qr).mpr (.inr ro)),?_,qr⟩
  intro re
  have vq := am_congr w qr (am_one_right w (cd_axis w hq.1)) am_refl re
  exact op_span_not_prime w two three four five read odd perfect hp pow base am free
    (am_move w av am_refl vq am_refl) hq

#print axioms op_span_not_prime
#print axioms op_span_composite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
