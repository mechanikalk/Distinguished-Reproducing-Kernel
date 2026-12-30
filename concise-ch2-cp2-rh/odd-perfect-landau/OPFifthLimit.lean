import OPFifthExclude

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


/-- Compare a dividing prime power and its reading with the
    full power and its reading in the identity 2n = v A σ(A).
    The multiplier is at least twenty-six. -/
theorem op_fifth_sum {F G J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (ff : am_mul Q e o F F G)
    (ge : IntrinsicSum Q G e J)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (power : DivisorRead Q e o a i b) (ab : am_mul Q e o a b h) (jh : am_mul Q e o J h y) :
    Within Q e o y s := by
  have hn := (count_read_counts w read.2).1
  obtain ⟨j,x,m,mult,full,hm,_,xm,free⟩ := op_strip w hp hn read.1
  have tx := (multiplicity_power w hp full p).1 am_refl
  obtain ⟨hx,nx⟩ := tally_input w tx
  have div := (multiplicity_power_test w hp tx pow).mpr ((multiplicity_power_test w hp mult pow).mp an)
  have px := cd_trans w ((multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nk) div
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨r,u,base,_⟩ := divisor_read_exists w hm (fun mo => free (cd_zero w hp.1 mo))
  have miss := ((op_missing_double w two hp full hm mm xm px free).mp odd).2
  obtain ⟨v,_,_,gcd,xv,_⟩ := (op_completion w hp full base xm read mm miss).mp perfect
  have jv := op_fifth_multiplier w two three four five ff ge read odd perfect hp full px base xm free gcd.1 xv
  obtain ⟨l',q,last,_,hq,_⟩ := divisor_read_exists w hx nx
  obtain ⟨a',_,xq⟩ := cd_mul w hx hq
  have qu := (op_chain_product w hp full free xm last base read).2
  have vs := am_compose w (aq_comm w xq (cd_axis w hq)) xv qu
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  have ax := divisor_within w ha nx div
  have low := op_mul_limits w hx hb ax (op_fort_compare w hp pow full power last ax) ab xq
  exact op_mul_limits w gcd.1 (count_mul w ha hb ab) jv low jh (aq_comm w vs (cd_axis w gcd.1))

/-- The divisor reading of a nonunit prime power strictly
    exceeds its leading term, so 26a² < 2n. -/
theorem op_fifth_limit {F G J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (ff : am_mul Q e o F F G)
    (ge : IntrinsicSum Q G e J)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (aa : am_mul Q e o a a h) (jh : am_mul Q e o J h y) : Smaller Q e o y s := by
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  have hF := rc_succ hl five
  have hJ := rc_succ (count_mul w hF hF ff) ge
  have nJ := roc_live w (count_mul w hF hF ff) ge
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨i,b,power,_,hb,_⟩ := divisor_read_exists w ha na
  obtain ⟨u,hu,ab⟩ := cd_mul w ha hb
  obtain ⟨z,_,ju⟩ := cd_mul w hJ hu
  have zs := op_fifth_sum w two three four five ff ge read odd perfect hp pow nk an power ab ju
  have low := op_growth_three_scale w ha na ((op_repeated_scan w hp pow power).1 nk) aa ab
  have yz := op_growth_three_scale w hJ nJ low jh ju
  have hy := count_mul w hJ (count_mul w ha ha aa) jh
  exact (op_bound w (count_read_counts w read.2).2.2 hy).resolve_left fun sy =>
    read_no_back w yz (within_trans w zs sy)

#print axioms op_fifth_sum
#print axioms op_fifth_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
