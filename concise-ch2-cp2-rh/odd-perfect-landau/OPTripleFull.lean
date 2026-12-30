import OPNotFivePower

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

theorem op_multiplier_six (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (hv : rc_count Q e o v) (av : am_mul Q e o a v u) : Smaller Q e o g v := by
  obtain ⟨⟨y,hy,gy⟩,_⟩ := op_multiplier_five w two three four five read odd perfect hp pow base am free hv av
  refine ⟨y,hy,?_,gy⟩
  intro yo
  have gv := (rc_add_zero w yo).mp gy
  have ag := am_move w av am_refl (am_rev gv) am_refl
  exact op_not_five_power w two three four five read odd perfect hp pow base am free
    (aq_comm w ag (cd_axis w (op_five_prime w two three four five).1))

/-- Three copies of each nonunit full power fit strictly inside
    its complementary factor. -/
theorem op_triple_full (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (hm : rc_count Q e o m) (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (ta : am_mul Q e o t a y) : Smaller Q e o y m := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,mm⟩ := plus m m
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have miss := ((op_missing_double w two hp pow hm mm am pa free).mp odd).2
  obtain ⟨v,r,x,gcd,av,hg,ug,pg,xv⟩ :=
    (op_completion w hp pow base am read mm miss).mp perfect
  have ng := op_reduced_gap w hp pa miss gcd.1 av ug pg xv
  obtain ⟨i,hi,ni,gi⟩ := op_multiplier_six w two three four five read odd perfect hp pow base am free gcd.1 av
  obtain ⟨q,hq,qe⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨b,ge⟩ := plus g e
  have bv : Within Q e o b v := ⟨q,hq,an_swap w (az_rotate w qe (an_swap w ge) (an_swap w gi))⟩
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have dt := (ri_double w two).mpr (az_rotate w (az_rotate w four two five) three ge)
  obtain ⟨n',_,dy⟩ := cd_mul w hd (count_mul w ht ha ta)
  have ba := am_compose w dt ta dy
  have nu := op_within_mul w ha bv (aq_comm w ba (cd_axis w ha)) av
  refine (op_bound w hm (count_mul w ht ha ta)).resolve_left ?_
  intro my
  have zn := op_within_mul w hd my ((ri_double w two).mpr mm) dy
  exact read_no_back w (show Smaller Q e o u z from ⟨r,hg,ng,ug⟩) (within_trans w zn nu)

#print axioms op_multiplier_six
#print axioms op_triple_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
