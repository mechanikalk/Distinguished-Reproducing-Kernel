import OPSeptNine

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

/-- A nonunit full power times nine is below twice its complement. -/
theorem op_sept_full {F S T U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (eight : IntrinsicSum Q S e T) (nine : IntrinsicSum Q T e U)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (hm : rc_count Q e o m) (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (ta : am_mul Q e o U a y) (mm : IntrinsicSum Q m m z) : Smaller Q e o y z := by
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have miss := ((op_missing_double w two hp pow hm mm am pa free).mp odd).2
  obtain ⟨v,g,x,gcd,av,hg,ug,pg,xv⟩ :=
    (op_completion w hp pow base am read mm miss).mp perfect
  have ng := op_reduced_gap w hp pa miss gcd.1 av ug pg xv
  have tv := op_sept_nine w two three four five seven eight nine
    read odd perfect hp pow pa base am free gcd.1 av
  have h3 := (count_prime_three w two three).1
  have ht := rc_succ (rc_succ (count_add w h3 (rc_succ h3 four) seven) eight) nine
  have yu := op_within_mul w ha tv (aq_comm w ta (cd_axis w ha)) av
  exact (op_bound w (count_add w hm hm mm) (count_mul w ht ha ta)).resolve_left
    (fun zy => read_no_back w (show Smaller Q e o u z from ⟨g,hg,ng,ug⟩) (within_trans w zy yu))

/-- Every nonunit dividing prime power satisfies 9a² < 2n. -/
theorem op_sept_limit {F S T U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (eight : IntrinsicSum Q S e T) (nine : IntrinsicSum Q T e U)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (aa : am_mul Q e o a a h) (th : am_mul Q e o U h y) : Smaller Q e o y s := by
  have hn := (count_read_counts w read.2).1
  have h3 := (count_prime_three w two three).1
  have ht := rc_succ (rc_succ (count_add w h3 (rc_succ h3 four) seven) eight) nine
  obtain ⟨j,b,m,tj,full,hm,_,bm,free⟩ := op_strip w hp hn read.1
  have ta := (multiplicity_power w hp pow p).1 am_refl
  have tb := (multiplicity_power w hp full p).1 am_refl
  have ha := (tally_input w ta).1
  obtain ⟨hb,nb⟩ := tally_input w tb
  have kj := (multiplicity_power_test w hp tj pow).mp an
  have div := (multiplicity_power_test w hp tb pow).mpr kj
  have ab := divisor_within w ha nb div
  have pb := cd_trans w ((multiplicity_support w hp ta).mpr nk) div
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨q,_,tq⟩ := cd_mul w ht hb
  obtain ⟨r,hr,nr,qr⟩ := op_sept_full w two three four five seven eight nine
    read odd perfect hp full pb hm bm free tq mm
  obtain ⟨u,_,bb⟩ := cd_mul w hb hb
  have hu := op_mul_limits w hb ha ab ab aa bb
  obtain ⟨x,_,tu⟩ := cd_mul w ht (count_mul w hb hb bb)
  have yx := op_within_mul w ht hu th tu
  have qb := am_compose w tq bb tu
  obtain ⟨v',_,bz⟩ := cd_mul w hb (count_add w hm hm mm)
  have bs := am_move w bz am_refl am_refl ((an_group w).single (ag_distrib w mm bm bm bz) perfect)
  obtain ⟨i,hi,br⟩ := cd_mul w hb hr
  have xs : Smaller Q e o x s := ⟨i,hi,aq_live w br nb nr,
    ag_distrib w qr (aq_comm w qb (cd_axis w hb)) br bs⟩
  exact (op_bound w (count_add w hn hn perfect) (count_mul w ht (count_mul w ha ha aa) th)).resolve_left
      (fun sy => read_no_back w xs (within_trans w sy yx))

#print axioms op_sept_full
#print axioms op_sept_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
