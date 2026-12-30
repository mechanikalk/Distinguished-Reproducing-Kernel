import OPNonaMultiplier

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

/-- Five copies of each nonunit full power fit strictly
    inside its complementary factor. -/
theorem op_nona_full {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (hm : rc_count Q e o m) (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (ta : am_mul Q e o F a y) : Smaller Q e o y m := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,mm⟩ := plus m m
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have miss := ((op_missing_double w two hp pow hm mm am pa free).mp odd).2
  obtain ⟨v,r,x,gcd,av,hg,ug,pg,xv⟩ :=
    (op_completion w hp pow base am read mm miss).mp perfect
  have ng := op_reduced_gap w hp pa miss gcd.1 av ug pg xv
  obtain ⟨i,hi,ni,gi⟩ := op_nona_multiplier w two three four five tt read odd perfect hp pow pa base am free gcd.1 av
  obtain ⟨q,hq,qe⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨b,ge⟩ := plus N e
  have bv : Within Q e o b v := ⟨q,hq,an_swap w (az_rotate w qe (an_swap w ge) (an_swap w gi))⟩
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have ht := rc_succ hl five
  obtain ⟨E,_,dl⟩ := cd_mul w hd hl
  obtain ⟨j',_,df⟩ := cd_mul w hd ht
  have eq := (an_group w).single (ag_distrib w five dl (am_one_right w (cd_axis w hd)) df)
    (az_rotate w (op_nona_eight w two three four tt dl) two ge)
  have dt := am_move w df am_refl am_refl eq
  obtain ⟨n',_,dy⟩ := cd_mul w hd (count_mul w ht ha ta)
  have ba := am_compose w dt ta dy
  have nu := op_within_mul w ha bv (aq_comm w ba (cd_axis w ha)) av
  refine (op_bound w hm (count_mul w ht ha ta)).resolve_left ?_
  intro my
  have zn := op_within_mul w hd my ((ri_double w two).mpr mm) dy
  exact read_no_back w (show Smaller Q e o u z from ⟨r,hg,ng,ug⟩) (within_trans w zn nu)

/-- Every nonunit dividing prime power satisfies 5a² < n. -/
theorem op_nona_limit {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (aa : am_mul Q e o a a h) (th : am_mul Q e o F h y) : Smaller Q e o y n := by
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
  obtain ⟨q,_,tq⟩ := cd_mul w ht hb
  obtain ⟨r,hr,nr,qr⟩ := op_nona_full w two three four five tt read odd perfect hp full pb hm bm free tq
  obtain ⟨u,_,bb⟩ := cd_mul w hb hb
  obtain ⟨v,_,ba⟩ := cd_mul w hb ha
  have hu := op_target_bound w ha ab aa ba (op_within_mul w hb ab ba bb)
  obtain ⟨x,_,tu⟩ := cd_mul w ht (count_mul w hb hb bb)
  have yx := op_within_mul w ht hu th tu
  have qb := am_compose w tq bb tu
  obtain ⟨i,hi,br⟩ := cd_mul w hb hr
  have xs : Smaller Q e o x n := ⟨i,hi,aq_live w br nb nr,
    ag_distrib w qr (aq_comm w qb (cd_axis w hb)) br bm⟩
  exact (op_bound w hn (count_mul w ht (count_mul w ha ha aa) th)).resolve_left
      (fun sy => read_no_back w xs (within_trans w sy yx))

#print axioms op_nona_full
#print axioms op_nona_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
