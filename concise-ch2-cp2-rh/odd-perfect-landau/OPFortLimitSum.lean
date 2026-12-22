import OPFortLimitRead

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

/-- The full reading bound descends to any nonunit dividing
    prime power, including all the terms below its leading term. -/
theorem op_fort_sum {F N S R T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N) (seven : IntrinsicSum Q t l S)
    (fourteen : IntrinsicSum Q S S R) (fifteen : IntrinsicSum Q R e T)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (power : DivisorRead Q e o a i b) (ab : am_mul Q e o a b h) (th : am_mul Q e o T h y) :
    Within Q e o y s := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hS := count_add w ht (rc_succ ht four) seven
  have hT := rc_succ (count_add w hS hS fourteen) fifteen
  obtain ⟨j,x,m,tj,full,hm,_,xm,free⟩ := op_strip w hp (count_read_counts w read.2).1 read.1
  have ta := (multiplicity_power w hp pow p).1 am_refl
  have tx := (multiplicity_power w hp full p).1 am_refl
  obtain ⟨hx,nx⟩ := tally_input w tx
  have kj := (multiplicity_power_test w hp tj pow).mp an
  have div := (multiplicity_power_test w hp tx pow).mpr kj
  have px := cd_trans w ((multiplicity_support w hp ta).mpr nk) div
  have ax := divisor_within w (tally_input w ta).1 nx div
  obtain ⟨l,v,last,_,hv,_⟩ := divisor_read_exists w hx nx
  obtain ⟨r,hr,xv⟩ := cd_mul w hx hv
  obtain ⟨u,_,tr⟩ := cd_mul w hT hr
  have bv := op_fort_compare w hp pow full power last ax
  have low := op_mul_limits w hx (count_read_counts w power.2).2.2 ax bv ab xv
  exact within_trans w (op_within_mul w hT low th tr)
    (op_fort_full w two three four five tt seven fourteen fifteen
      read odd perfect hp full px hm xm free last xv tr)

/-- The first two terms already give 15a(a + a/p) ≤ 2n. -/
theorem op_fort_pair {F N S R T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N) (seven : IntrinsicSum Q t l S)
    (fourteen : IntrinsicSum Q S S R) (fifteen : IntrinsicSum Q R e T)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (px : am_mul Q e o p x a) (ax : IntrinsicSum Q a x z)
    (az : am_mul Q e o a z h) (th : am_mul Q e o T h y) : Within Q e o y s := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hS := count_add w ht (rc_succ ht four) seven
  have hT := rc_succ (count_add w hS hS fourteen) fifteen
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨i,b,power,_,hb,_⟩ := divisor_read_exists w ha na
  obtain ⟨q,j,u,_,_,pq,prev,au⟩ := op_fort_tail w hp pow nk power
  have xq := (am_cancel w hp.2.1 px pq).mpr am_refl
  have zb := (op_shift w ((ag_rows w am_refl xq am_refl).mp ax) au).mpr (op_sum_bound w prev)
  obtain ⟨v,hv,ab⟩ := cd_mul w ha hb
  obtain ⟨r,_,tv⟩ := cd_mul w hT hv
  exact within_trans w (op_within_mul w hT (op_within_mul w ha zb az ab) th tv)
    (op_fort_sum w two three four five tt seven fourteen fifteen
      read odd perfect hp pow nk an power ab tv)

#print axioms op_fort_sum
#print axioms op_fort_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
