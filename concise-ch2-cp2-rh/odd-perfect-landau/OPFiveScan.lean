import OPPrimeRepeat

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

/-- If the multiplier were five, split off the fourth power of
    the prime supplying five and bound both factors at length j. -/
theorem op_five_scan (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p g)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (base : DivisorRead Q e o m c u) (om : ¬ CountDvd Q e o d m)
    (ou : ¬ CountDvd Q e o d u) (ga : am_mul Q e o g a u)
    (gb : am_mul Q e o g b z) : ¬ IntrinsicSum Q m m z := by
  intro mm
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hg := op_five_prime w two three four five
  obtain ⟨q,r,v,i,x,h',b',y,c',s,hq,oq,qg,fourth,rv,raw,pb,gx,px,hy,yy,rest,sa⟩ :=
    op_five_split w two three four five hp odd ne pow ga base om ou
  have hr := (count_read_counts w raw.2).1
  have hv := count_mul w hy hy yy
  have vm : CountDvd Q e o v m := ⟨r,hr,aq_comm w rv (cd_axis w hv)⟩
  have ov : ¬ CountDvd Q e o d v := fun dv => om (cd_trans w dv vm)
  obtain ⟨f',hf,qq⟩ := cd_mul w hq.1 hq.1
  have second := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  have ff := (rpow_add_iff w second second ((ri_double w two).mp (op_four w two three four))).mp fourth
  have qm := cd_trans w (show CountDvd Q e o q f' from ⟨q,hq.1,qq⟩)
    (cd_trans w (show CountDvd Q e o f' r from ⟨f',hf,ff⟩) ⟨v,hv,rv⟩)
  have hb := (count_read_counts w power.2).2.2
  have qb := (count_euclid w hq hg.1 hb gb (cd_add w qm qm mm)).resolve_left (by
    rintro ⟨k',hk',qk⟩
    have ke := (hg.2.2.2 q k' hq.1 hk' qk).resolve_left hq.2.2.1
    exact qg (am_rev (am_congr w qk (am_one_right w (cd_axis w hq.1)) am_refl ke)))
  have pg := op_period_five_class w two three four five hp hq fourth raw px ne
  have gd := fixed_small_nonmultiple w hg.1 hg.2.1 hd nd
    ⟨t,ht,roc_live w hd three,an_swap w (az_rotate w four two five)⟩
  have dm := (ri_double w two).mpr mm
  have db := op_peel w hg hb gb hd gd ⟨m,(count_read_counts w base.2).1,dm⟩
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w nd hd (op_four w two three four) dm
      (cd_trans w lb ⟨g,hg.1,aq_comm w gb (cd_axis w hb)⟩))
  have pl := (op_both_classes w two three four hp odd pow power db miss).1
  obtain ⟨j,ke⟩ := plus k e
  have hj := rc_succ (rpow_count pow) ke
  obtain ⟨m',hm',sq⟩ := (op_square_read w two base om).mp ou
  obtain ⟨v',_,gg⟩ := cd_mul w hg.1 hg.1
  obtain ⟨vj,dj⟩ := op_five_length w two three four five hp odd pg pow power base hm' sq om ga gb mm ke gg
  obtain ⟨i',hi',di⟩ := id dj
  obtain ⟨z',_,trip,_⟩ := rpow_total w (cd_axis w hg.1) hj
  have hz := op_period_power_count w hg.1 trip
  have fz := op_period_five w two three four five hp hq oq pb qq fourth raw gx
    pow power qb ke hi' ((ri_double w two).mp di) trip
  obtain ⟨p',hp',zz⟩ := cd_mul w hz hz
  have rp := op_mul_limits w hz hf fz fz ff zz
  obtain ⟨k',hk',gj⟩ := cd_mul w hg.1 hj
  obtain ⟨l',hl',kk⟩ := cd_mul w hk' hk'
  have nk := aq_live w gj hg.2.1 (roc_live w (rpow_count pow) ke)
  obtain ⟨N,R,I,S,pr,nk',ar,last,zs⟩ := op_prime_repeat w hg hl five hp pg pow power ke gj gb
  have vl := divisor_within w hv (aq_live w kk nk nk) (op_square_cycle w two hp pr rest
    (cd_trans w sa ar) last (cd_trans w (cd_add w vm vm mm) zs) ov hy yy nk' kk)
  obtain ⟨a',_,zl⟩ := cd_mul w hp' hl'
  have ma := op_mul_limits w hp' hv rp vl rv zl
  obtain ⟨d',dd⟩ := plus a' a'
  have zd := op_within_mul w hd ma dm ((ri_double w two).mpr dd)
  have ud := within_trans w (op_within_mul w hg.1 (op_sum_bound w power) ga gb) zd
  exact read_no_back w (op_growth_five w two three four five hp pl pg pow ke gg vj dj
    gj kk trip zz zl dd ga) ud

#print axioms op_five_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
