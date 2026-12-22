import OPNonaLimit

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

variable {S L W N : X}

/-- For every odd prime multiplier S the residual square v is at
    most (SL)². The donor gap gives m ≤ 4pv² before substituting
    this bound. -/
theorem op_prime_scale_complement (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hS : CountPrime Q e o S) (sd : ¬ CountDvd Q e o S d) (ds : ¬ CountDvd Q e o d S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) (sa : am_mul Q e o S a u)
    (ke : IntrinsicSum Q k e L) (sl : am_mul Q e o S L W) (square : am_mul Q e o W W N)
    (nn : am_mul Q e o N N x) (px : am_mul Q e o p x y) (ly : am_mul Q e o l y z) :
    Within Q e o m z := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  have dp := op_twice w (count_one w) hp.2.1 ⟨p,hp.1,am_one_left⟩ hp.2.2.1 two
  obtain ⟨sm,_,_,om,ou,h,b,Z,first,sb,mm⟩ :=
    op_prime_multiplier w two hS sd ds read odd perfect hp pow base am free sa
  obtain ⟨Y,hY,yy⟩ := (op_square_read w two base om).mp ou
  obtain ⟨q,k',r,v,i,W,c',s',b',X',hq,full,rv,second,rest,ws,div,sv,hb',sq,qq,high⟩ :=
    op_sept_split w two hS hp pow base om ou sa sm hY yy
  obtain ⟨hv,_,hs⟩ := count_read_counts w rest.2
  have vm : CountDvd Q e o v m :=
    ⟨r,(count_read_counts w second.2).1,aq_comm w rv (cd_axis w hv)⟩
  obtain ⟨I,hI,ss⟩ := cd_mul w hS.1 hS.1
  obtain ⟨low,bound⟩ :=
    op_sept_bound w two hS hp pow first sb mm om ke sl square rest vm sv hb' sq div ss
  obtain ⟨U,ii⟩ := plus I I
  obtain ⟨P',_,ps⟩ := cd_mul w hp.1 hs
  obtain ⟨T,pp⟩ := plus P' P'
  have ip := op_mul_limits w hp.1 hI dp low ((ri_double w two).mpr ii) ps
  have rm : CountDvd Q e o r m := ⟨v,hv,rv⟩
  have rt := op_sept_gap_limit w hS hp pow first hq full second hs sb (cd_add w rm rm mm)
    ws sa ps ss ii ip qq high pp
  obtain ⟨V,vv⟩ := plus v v
  have small := op_sept_residual w hS first sb mm sa second rv ws hv hs vv
  obtain ⟨A,hA,cc⟩ := cd_mul w hv hv
  obtain ⟨B,hB,pa⟩ := cd_mul w hp.1 hA
  obtain ⟨C,_,lb⟩ := cd_mul w hl hB
  have cap := op_sept_cap w two three four hp.1 hv rv small vv ps pp rt cc pa lb
  have hM := count_mul w hS.1 (rc_succ (rpow_count pow) ke) sl
  have ax := op_mul_limits w (count_mul w hM hM square) hv bound bound cc nn
  exact within_trans w cap (op_within_mul w hl (op_within_mul w hp.1 ax pa px) lb ly)

/-- The full power lies below its complement, so a < m ≤ 4p(SL)⁴. -/
theorem op_prime_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hS : CountPrime Q e o S) (sd : ¬ CountDvd Q e o S d) (ds : ¬ CountDvd Q e o d S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) (sa : am_mul Q e o S a u)
    (ke : IntrinsicSum Q k e L) (sl : am_mul Q e o S L W) (square : am_mul Q e o W W N)
    (nn : am_mul Q e o N N x) (px : am_mul Q e o p x y) (ly : am_mul Q e o l y z) :
    Smaller Q e o a m ∧ Within Q e o m z :=
  ⟨op_power_limit w two three four read odd perfect hp pow (count_read_counts w base.2).1 am free,
    op_prime_scale_complement w two three four hS sd ds read odd perfect hp pow base am free sa
      ke sl square nn px ly⟩

#print axioms op_prime_scale_complement
#print axioms op_prime_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
