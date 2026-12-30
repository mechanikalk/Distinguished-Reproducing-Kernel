import OPFortMiss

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

/-- Excluding the lower endpoint forces the common multiplier
    of every nonunit full power strictly above fourteen. -/
theorem op_fort_multiplier {F N S R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (seven : IntrinsicSum Q t l S) (fourteen : IntrinsicSum Q S S R)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Smaller Q e o R v := by
  obtain ⟨i,hi,ri⟩ := op_deca_multiplier w two three four five tt seven
    ((ri_double w two).mpr fourteen) read odd perfect hp pow pa base am free hv av
  refine ⟨i,hi,?_,ri⟩
  intro io
  have rv := (rc_add_zero w io).mp ri
  exact op_fort_miss w two three four five seven fourteen read odd perfect hp pow pa base am free
    (am_move w (aq_comm w av (cd_axis w hv)) (am_rev rv) am_refl am_refl)

/-- Keep the whole divisor sum of the full power. The same
    multiplier gives 2n = v a σ(a) with v at least fifteen. -/
theorem op_fort_full {F N S R T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N) (seven : IntrinsicSum Q t l S)
    (fourteen : IntrinsicSum Q S S R) (fifteen : IntrinsicSum Q R e T)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (hm : rc_count Q e o m) (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (power : DivisorRead Q e o a i b) (ab : am_mul Q e o a b h) (th : am_mul Q e o T h y) :
    Within Q e o y s := by
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  have miss := ((op_missing_double w two hp pow hm mm am pa free).mp odd).2
  obtain ⟨v,r,x,gcd,av,_⟩ := (op_completion w hp pow base am read mm miss).mp perfect
  have rv := op_fort_multiplier w two three four five tt seven fourteen
    read odd perfect hp pow pa base am free gcd.1 av
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  have hh := count_mul w ha hb ab
  have bu := (op_chain_product w hp pow free am power base read).2
  have hv := am_compose w (aq_comm w ab (cd_axis w hb)) av bu
  exact op_within_mul w hh (op_many_succ w rv fifteen) (aq_comm w th (cd_axis w hh)) hv

#print axioms op_fort_multiplier
#print axioms op_fort_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
