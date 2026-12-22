import OPOctBoundMiss

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Nineteen misses two and three. Each prime divisor is at
    least five, leaving no nontrivial split below four times five. -/
theorem op_oct_nineteen {F N E T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (ei : IntrinsicSum Q E e i) (lf : am_mul Q e o l F T) :
    IntrinsicSum Q i e T ∧ CountPrime Q e o i := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hn := count_mul w ht.1 ht.1 tt
  have he := count_mul w hd hn de
  obtain ⟨b,ten⟩ := (an_group w).reversible.toProbeSum.total F F
  have nb := bezout_translate w five (op_deca_back_nine w two three four five tt) ten
  have db := op_reassociate w (op_four w two three four) ((ri_double w two).mpr ten) lf
  have it := bezout_translate w two ei (ag_distrib w nb de (am_one_right w (cd_axis w hd)) db)
  have oi := op_oct_successor w two ⟨N,hn,de⟩ ei
  have te := cd_trans w (show CountDvd Q e o t N from ⟨t,ht.1,tt⟩)
    (show CountDvd Q e o N E from ⟨d,hd,aq_comm w de (cd_axis w hn)⟩)
  have free : ¬ CountDvd Q e o t i := by
    intro ti
    obtain ⟨x,hx,tx⟩ := cd_diff w ht.1 one te ti ei
    exact ht.2.2.1 (factor_one w ht.1 hx tx).1
  have ne : ¬ SameRow Q i e := fun ie =>
    aq_live w de (roc_live w one two) (aq_live w tt ht.2.1 ht.2.1)
      (rc_injective w ei ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ie)
  refine ⟨it,op_low_prime w (rc_succ he ei) (roc_live w he ei) ne hl lf
    ⟨e,one,am_one_live w,it⟩ ?_⟩
  intro q hq qi
  have oq : ¬ CountDvd Q e o d q := fun dq => oi (cd_trans w dq qi)
  have fq := (op_odd_prime_gap w two three (az_rotate w four two five) hq oq).2.resolve_left
    (fun qt => free (cd_move w qi qt am_refl))
  exact ⟨within_trans w ⟨e,one,five⟩ fq,fq⟩

/-- Eighteen fails the complementary readings, nineteen is
    prime and twenty contains four. Every multiplier reaches
    the successor of four times five. -/
theorem op_oct_multiplier {F T J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (lf : am_mul Q e o l F T) (tj : IntrinsicSum Q T e J)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Within Q e o J v := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨N,hN,tt⟩ := cd_mul w ht ht
  obtain ⟨E,_,de⟩ := cd_mul w hd hN
  obtain ⟨i,ei⟩ := (an_group w).reversible.toProbeSum.total E e
  obtain ⟨it,hi⟩ := op_oct_nineteen w two three four five tt de ei lf
  obtain ⟨x,hx,ex⟩ := op_quin_multiplier w two three four five tt de
    read odd perfect hp pow pa base am free hv av
  have nx : ¬ SameRow Q x o := fun xo =>
    op_oct_miss w two three four five tt de read odd perfect hp pow pa base am free
      (am_move w (aq_comm w av (cd_axis w hv)) (am_rev ((rc_add_zero w xo).mp ex)) am_refl am_refl)
  obtain ⟨y,hy,iy⟩ := op_many_succ w (show Smaller Q e o E v from ⟨x,hx,nx,ex⟩) ei
  have ny : ¬ SameRow Q y o := fun yo =>
    op_span_not_prime w two three four five read odd perfect hp pow base am free
      (am_move w av am_refl (am_rev ((rc_add_zero w yo).mp iy)) am_refl) hi
  obtain ⟨z,hz,tz⟩ := op_many_succ w (show Smaller Q e o i v from ⟨y,hy,ny,iy⟩) it
  have miss := (op_multiplier_five w two three four five read odd perfect hp pow base am free hv av).2
  refine op_many_succ w (show Smaller Q e o T v from ⟨z,hz,?_,tz⟩) tj
  intro zo
  exact miss ⟨F,rc_succ (rc_succ ht four) five,am_move w lf am_refl am_refl ((rc_add_zero w zo).mp tz)⟩

#print axioms op_oct_nineteen
#print axioms op_oct_multiplier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
