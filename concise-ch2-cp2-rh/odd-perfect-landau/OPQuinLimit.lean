import OPQuinLimitMultiplier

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

/-- Compare 2n = v A σ(A) with eighteen copies of a σ(a)
    for any dividing power a of the same prime. -/
theorem op_quin_sum {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (power : DivisorRead Q e o a i b) (ab : am_mul Q e o a b h) (nh : am_mul Q e o N h y) :
    Within Q e o y n := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hN := count_mul w ht ht tt
  have hn := (count_read_counts w read.2).1
  obtain ⟨j,x,m,tj,full,hm,_,xm,free⟩ := op_strip w hp hn read.1
  have tx := (multiplicity_power w hp full p).1 am_refl
  obtain ⟨hx,nx⟩ := tally_input w tx
  have div := (multiplicity_power_test w hp tx pow).mpr ((multiplicity_power_test w hp tj pow).mp an)
  have px := cd_trans w ((multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nk) div
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨r,u,base,_⟩ := divisor_read_exists w hm (fun mo => free (cd_zero w hp.1 mo))
  have miss := ((op_missing_double w two hp full hm mm xm px free).mp odd).2
  obtain ⟨v,_,_,gcd,xv,_⟩ := (op_completion w hp full base xm read mm miss).mp perfect
  obtain ⟨E,_,de⟩ := cd_mul w hd hN
  have ev := op_quin_multiplier w two three four five tt de read odd perfect hp full px base xm free gcd.1 xv
  obtain ⟨l,q,last,_,hq,_⟩ := divisor_read_exists w hx nx
  obtain ⟨a',_,xq⟩ := cd_mul w hx hq
  have qu := (op_chain_product w hp full free xm last base read).2
  have vs := am_compose w (aq_comm w xq (cd_axis w hq)) xv qu
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  have ax := divisor_within w ha nx div
  have low := op_mul_limits w hx hb ax (op_fort_compare w hp pow full power last ax) ab xq
  have hh := count_mul w ha hb ab
  have hy := count_mul w hN hh nh
  obtain ⟨g,_,dy⟩ := cd_mul w hd hy
  exact op_limit_cancel w hd (roc_live w one two) hy hn dy ((ri_double w two).mpr perfect)
    (op_mul_limits w gcd.1 hh ev low (am_compose w de nh dy) (aq_comm w vs (cd_axis w gcd.1)))

/-- Every nonunit dividing prime power satisfies 9a² < n. -/
theorem op_quin_limit {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (aa : am_mul Q e o a a h) (nh : am_mul Q e o N h y) : Smaller Q e o y n := by
  have ht := count_prime_three w two three
  have hN := count_mul w ht.1 ht.1 tt
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨i,b,power,_,hb,_⟩ := divisor_read_exists w ha na
  obtain ⟨x,j,r,_,_,_,prev,ar⟩ := op_fort_tail w hp pow nk power
  obtain ⟨hx,_,hr⟩ := count_read_counts w prev.2
  obtain ⟨u,hu,ab⟩ := cd_mul w ha hb
  obtain ⟨z,_,nu⟩ := cd_mul w hN hu
  have zn := op_quin_sum w two three four five tt read odd perfect hp pow nk an power ab nu
  have low := op_growth_three_scale w ha na ⟨r,hr,(divisor_prefix_live w hx prev.2 prev.1).2,ar⟩ aa ab
  have yz := op_growth_three_scale w hN (aq_live w tt ht.2.1 ht.2.1) low nh nu
  have hy := count_mul w hN (count_mul w ha ha aa) nh
  exact (op_bound w (count_read_counts w read.2).1 hy).resolve_left fun ny =>
    read_no_back w yz (within_trans w zn ny)

#print axioms op_quin_sum
#print axioms op_quin_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
