import OPStairSquare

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

/-- If 5C = 3σ(p^k) with C an odd square, then three divides
    the reading and hence p−1. Thus p returns at C at length
    j = k+1. But 2j² < p^k ≤ σ(p^k) ≤ 2C rules out C dividing j²
    when the reading of C is p^k. -/
theorem op_stair_residual {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (om : ¬ CountDvd Q e o d m) (tb : am_mul Q e o t b m)
    (fr : am_mul Q e o F r m) (hy : rc_count Q e o y) (yy : am_mul Q e o y y r)
    (scan : DivisorRead Q e o r c v) (va : SameRow Q v a) : False := by
  have one := count_one w
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hf := op_five_prime w two three four five
  have hr := count_mul w hy hy yy
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  have tf := az_rotate w four two five
  have miss : ¬ CountDvd Q e o t F := op_distinct_free w hf ht (fun eq =>
    read_no_back w ⟨d,hd,roc_live w one two,tf⟩ ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩)
  have tr := (count_euclid w ht hf.1 hr fr ⟨b,hb,tb⟩).resolve_left miss
  have ty := (count_euclid w ht hy hy yy tr).elim (fun h => h) (fun h => h)
  obtain ⟨N,hN,tt⟩ := cd_mul w ht.1 ht.1
  have rm : CountDvd Q e o r m := ⟨F,hf.1,aq_comm w fr (cd_axis w hr)⟩
  have hit := op_unscale w ht.2.1 ht.1 tt tb (cd_trans w (op_pair_dvd w ht.1 hy ty ty tt yy) rm)
  have dk := (cd_decide w hd (rpow_count pow)).resolve_right fun miss =>
    om (cd_trans w ((op_power_parity w two hp odd pow first).mpr miss)
      ⟨t,ht.1,aq_comm w tb (cd_axis w hb)⟩)
  obtain ⟨j,kj⟩ := plus k e
  obtain ⟨pt,tj⟩ := op_donor_three_class w two three hp pow first dk kj hit
  have low := (op_odd_prime_gap w two three tf hp odd).2.resolve_left fun eq => by
    obtain ⟨i,hi,ti⟩ := residue_dvd_transport w ht.1 pt (cd_move w (cd_self w ht.1) am_refl (am_rev eq))
    exact ht.2.2.1 (factor_one w ht.1 hi ti).1
  obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ti := residue_gap_dvd w ht.1 hi (an_swap w ie) (residue_symm pt)
  obtain ⟨z,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨x,_,ib⟩ := cd_mul w hi hb
  have ex := an_swap w (op_geometric w hp pow first ie pa ib)
  have rx := cd_trans w rm (op_pair_dvd w hb hb ti (cd_self w hb) tb ib)
  have nj := roc_live w (rpow_count pow) kj
  have hj := rc_succ (rpow_count pow) kj
  obtain ⟨g,hg,jj⟩ := cd_mul w hj hj
  have div := op_stair_square w two hp pow scan (cd_move w (cd_self w ha) (am_rev va) am_refl)
    (fun dr => om (cd_trans w dr rm)) hy yy (rpow_succ pow kj pa) ex rx jj
  have big := (op_shift w (an_swap w three) (an_swap w kj)).mp (divisor_within w ht.1 nj tj)
  obtain ⟨s,gg⟩ := plus g g
  have gap := op_power_growth w two three four five hp.1 low pow kj jj gg big
  obtain ⟨S,fe⟩ := plus F e
  have ts := (ri_double w two).mpr (az_rotate w tf three fe)
  obtain ⟨u,_,ds⟩ := cd_mul w ht.1 (count_add w hg hg gg)
  have mu := op_mul_limits w (rc_succ hf.1 fe) hr ⟨e,one,fe⟩
    (divisor_within w hr (aq_live w jj nj nj) div) fr
    (am_compose w (aq_comm w ts (cd_axis w ht.1)) ((ri_double w two).mpr gg) ds)
  exact read_no_back w gap (within_trans w (op_sum_bound w first)
    (op_limit_cancel w ht.1 ht.2.1 hb (count_add w hg hg gg) tb ds mu))

#print axioms op_stair_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
