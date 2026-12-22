import OPSeptScan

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

/-- The same odd perfect count would have to satisfy both
    complementary readings at seven. -/
theorem op_sept_miss {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (sa : am_mul Q e o S a u) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have hS := op_seven_prime w two three four seven
  have ds : Smaller Q e o d S := ⟨F,rc_succ (rc_succ (rc_succ hd three) four) five,
    roc_live w (rc_succ (rc_succ hd three) four) five,az_rotate w three (an_swap w five) seven⟩
  have sd := fixed_small_nonmultiple w hS.1 hS.2.1 hd nd ds
  have os : ¬ CountDvd Q e o d S := by
    rintro ⟨x,hx,dx⟩
    have de : ¬ SameRow Q d e := fun eq => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
    have xe := (hS.2.2.2 d x hd hx dx).resolve_left de
    exact sd (cd_move w (cd_self w hd) (am_rev (am_congr w dx
      (am_one_right w (cd_axis w hd)) am_refl xe)) am_refl)
  obtain ⟨sm,_,op',om,ou,h,b,z,first,sb,mm⟩ :=
    op_prime_multiplier w two hS sd os read odd perfect hp pow base am free sa
  have hb := (count_read_counts w first.2).2.2
  have dm := (ri_double w two).mpr mm
  have db := op_peel w hS hb sb hd sd ⟨m,(count_read_counts w base.2).1,dm⟩
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w nd hd (op_four w two three four) dm
      (cd_trans w lb ⟨S,hS.1,aq_comm w sb (cd_axis w hb)⟩))
  have pl := (op_both_classes w two three four hp op' pow first db miss).1
  exact op_sept_scan w two three four five seven hp pl pow first base om ou sm sa sb mm

/-- The common multiplier exceeds seven. -/
theorem op_sept_multiplier {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Smaller Q e o S v := by
  obtain ⟨g,six⟩ := (an_group w).reversible.toProbeSum.total t t
  obtain ⟨i,hi,si⟩ := op_stair_multiplier w two three four five six (bezout_translate w four six seven)
    read odd perfect hp pow pa base am free hv av
  refine ⟨i,hi,?_,si⟩
  intro io
  have sv := (rc_add_zero w io).mp si
  exact op_sept_miss w two three four five seven read odd perfect hp pow base am free
    (am_move w (aq_comm w av (cd_axis w hv)) (am_rev sv) am_refl am_refl)

#print axioms op_sept_miss
#print axioms op_sept_multiplier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
