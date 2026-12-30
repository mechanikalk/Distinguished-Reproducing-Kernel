import OPSeptBound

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

/-- The two readings would give both m ≤ 4pC² and 4pC² < p^k,
    although m is at least p^k. -/
theorem op_sept_scan {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (base : DivisorRead Q e o m c u) (om : ¬ CountDvd Q e o d m) (ou : ¬ CountDvd Q e o d u)
    (sm : CountDvd Q e o S m) (sa : am_mul Q e o S a u)
    (sb : am_mul Q e o S b z) (mm : IntrinsicSum Q m m z) : False := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  have hS := op_seven_prime w two three four seven
  obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ni : ¬ SameRow Q i o := fun io => hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  have li := residue_gap_dvd w hl hi (an_swap w ie) (residue_symm pl)
  have fp := (op_shift w (an_swap w five) (an_swap w ie)).mpr (divisor_within w hl ni li)
  have dp := within_trans w (show Within Q e o d F from ⟨t,ht,an_swap w (az_rotate w four two five)⟩) fp
  obtain ⟨g,_,gg⟩ := cd_mul w hF hF
  obtain ⟨j,ke⟩ := plus k e
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base om).mp ou
  have big := op_sept_length w two three four five seven hp pl pow first ke hy yy om base sa sb mm gg
  obtain ⟨q,k',r,v,i',W,c',s,b',x,hq,full,rv,second,rest,ws,div,sv,hb',sq,qq,high⟩ :=
    op_sept_split w two hS hp pow base om ou sa sm hy yy
  obtain ⟨hv,_,hs⟩ := count_read_counts w rest.2
  have vm : CountDvd Q e o v m :=
    ⟨r,(count_read_counts w second.2).1,aq_comm w rv (cd_axis w hv)⟩
  obtain ⟨L,hL,sj⟩ := cd_mul w hS.1 (rc_succ (rpow_count pow) ke)
  obtain ⟨N,_,ll⟩ := cd_mul w hL hL
  obtain ⟨I,hi',ss⟩ := cd_mul w hS.1 hS.1
  obtain ⟨low,bound⟩ := op_sept_bound w two hS hp pow first sb mm om ke sj ll rest vm sv hb' sq div ss
  obtain ⟨U,ii⟩ := plus I I
  obtain ⟨P',_,ps⟩ := cd_mul w hp.1 hs
  obtain ⟨T,pp⟩ := plus P' P'
  have ip := op_mul_limits w hp.1 hi' dp low ((ri_double w two).mpr ii) ps
  have rm : CountDvd Q e o r m := ⟨v,hv,rv⟩
  have rt := op_sept_gap_limit w hS hp pow first hq full second hs sb (cd_add w rm rm mm)
    ws sa ps ss ii ip qq high pp
  obtain ⟨V,vv⟩ := plus v v
  have small := op_sept_residual w hS first sb mm sa second rv ws hv hs vv
  obtain ⟨X',hX,cc⟩ := cd_mul w hv hv
  obtain ⟨Y,hY,px⟩ := cd_mul w hp.1 hX
  obtain ⟨Z,_,ly⟩ := cd_mul w hl hY
  have cap := op_sept_cap w two three four hp.1 hv rv small vv ps pp rt cc px ly
  have gs := op_sept_growth w two three four five seven gg hp.1 fp pow ke big hv bound sj ll cc px ly
  have ds : Within Q e o d S := within_trans w ⟨e,count_one w,three⟩ ⟨l,hl,seven⟩
  have ha := (count_read_counts w first.2).1
  obtain ⟨u',_,da⟩ := cd_mul w hd ha
  have am := op_limit_cancel w hd (roc_live w (count_one w) two) ha (count_read_counts w base.2).1
    da ((ri_double w two).mpr mm) (op_target_bound w ha ds da sa (op_within_mul w hS.1
      (op_sum_bound w first) sa sb))
  exact read_no_back w gs (within_trans w am cap)

#print axioms op_sept_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
