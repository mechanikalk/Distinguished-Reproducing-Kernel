import OPDecaLimitMultiplier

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

/-- Seven copies of any nonunit full power fit strictly inside its complement. -/
theorem op_deca_full {F N S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N) (seven : IntrinsicSum Q t l S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (hm : rc_count Q e o m) (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (sa : am_mul Q e o S a y) : Smaller Q e o y m := by
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have miss := ((op_missing_double w two hp pow hm mm am pa free).mp odd).2
  obtain ⟨v,r,x,gcd,av,hg,ug,pg,xv⟩ :=
    (op_completion w hp pow base am read mm miss).mp perfect
  have ng := op_reduced_gap w hp pa miss gcd.1 av ug pg xv
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hS := count_add w ht (rc_succ ht four) seven
  obtain ⟨R,_,dr⟩ := cd_mul w hd hS
  have rv := op_deca_multiplier w two three four five tt seven dr
    read odd perfect hp pow pa base am free gcd.1 av
  have hy := count_mul w hS ha sa
  obtain ⟨b,_,dy⟩ := cd_mul w hd hy
  have ra := am_compose w dr sa dy
  have bu := op_within_mul w ha rv (aq_comm w ra (cd_axis w ha)) av
  refine (op_bound w hm hy).resolve_left ?_
  intro my
  have zb := op_within_mul w hd my ((ri_double w two).mpr mm) dy
  exact read_no_back w (show Smaller Q e o u z from ⟨r,hg,ng,ug⟩) (within_trans w zb bu)

/-- Every nonunit dividing prime power satisfies 7a² < n. -/
theorem op_deca_limit {F N S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N) (seven : IntrinsicSum Q t l S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (aa : am_mul Q e o a a h) (th : am_mul Q e o S h y) : Smaller Q e o y n := by
  have hn := (count_read_counts w read.2).1
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hS := count_add w ht (rc_succ ht four) seven
  obtain ⟨j,b,m,tj,full,hm,_,bm,free⟩ := op_strip w hp hn read.1
  have ta := (multiplicity_power w hp pow p).1 am_refl
  have tb := (multiplicity_power w hp full p).1 am_refl
  have ha := (tally_input w ta).1
  obtain ⟨hb,nb⟩ := tally_input w tb
  have kj := (multiplicity_power_test w hp tj pow).mp an
  have div := (multiplicity_power_test w hp tb pow).mpr kj
  have ab := divisor_within w ha nb div
  have pb := cd_trans w ((multiplicity_support w hp ta).mpr nk) div
  obtain ⟨q,_,sq⟩ := cd_mul w hS hb
  have qm := op_deca_full w two three four five tt seven read odd perfect hp full pb hm bm free sq
  obtain ⟨u,hu,bb⟩ := cd_mul w hb hb
  have low := op_mul_limits w hb ha ab ab aa bb
  obtain ⟨x,_,su⟩ := cd_mul w hS hu
  have yx := op_within_mul w hS low th su
  have bq := aq_comm w (am_compose w sq bb su) (cd_axis w hb)
  exact op_limit_strict w (count_mul w hS (count_mul w ha ha aa) th) hn yx
    (op_growth_three_scale w hb nb qm bq bm)

#print axioms op_deca_full
#print axioms op_deca_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
