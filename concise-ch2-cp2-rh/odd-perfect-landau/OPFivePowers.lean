import OPMultiplierFive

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

/-- A nonunit full power times five is below twice its complement. -/
theorem op_five_full (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (hm : rc_count Q e o m) (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (ta : am_mul Q e o g a y) (mm : IntrinsicSum Q m m z) : Smaller Q e o y z := by
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have miss := ((op_missing_double w two hp pow hm mm am pa free).mp odd).2
  obtain ⟨v,r,x,gcd,av,hg,ug,pg,xv⟩ :=
    (op_completion w hp pow base am read mm miss).mp perfect
  have ng := op_reduced_gap w hp pa miss gcd.1 av ug pg xv
  have tv := (op_multiplier_five w two three four five read odd perfect hp pow base am free gcd.1 av).1
  have ht := rc_succ (rc_succ (rc_succ (rc_succ (count_one w) two) three) four) five
  have yu := op_within_mul w ha tv (aq_comm w ta (cd_axis w ha)) av
  exact (op_bound w (count_add w hm hm mm) (count_mul w ht ha ta)).resolve_left
    (fun zy => read_no_back w (show Smaller Q e o u z from ⟨r,hg,ng,ug⟩) (within_trans w zy yu))

/-- Every nonunit dividing prime power satisfies 5a² < 2n. -/
theorem op_five_powers (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (aa : am_mul Q e o a a h) (th : am_mul Q e o g h y) : Smaller Q e o y s := by
  have hn := (count_read_counts w read.2).1
  have ht := rc_succ (rc_succ (rc_succ (rc_succ (count_one w) two) three) four) five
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
  obtain ⟨r,hr,nr,qr⟩ := op_five_full w two three four five read odd perfect hp full pb hm bm free tq mm
  obtain ⟨u,_,bb⟩ := cd_mul w hb hb
  obtain ⟨v,_,ba⟩ := cd_mul w hb ha
  have hu := op_target_bound w ha ab aa ba (op_within_mul w hb ab ba bb)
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

#print axioms op_five_full
#print axioms op_five_powers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
