import OPClassElevenPrime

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

/-- At any positive even exponent, the previous reading exceeds
    the preceding power, hence reaches four. The current reading
    therefore exceeds three times four. -/
theorem op_class_eleven_floor {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tl : am_mul Q e o t l x) (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q j y) (nj : ¬ SameRow Q j o)
    (scan : DivisorRead Q e o y h b) (dj : CountDvd Q e o d j) :
    Smaller Q e o x b := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  obtain ⟨i,hi,ij⟩ := (rc_cases (rpow_count full)).resolve_left nj
  have ni : ¬ SameRow Q i o := by
    intro io
    obtain ⟨a,ha,da⟩ := cd_move w dj am_refl (am_rev ((rc_add_zero w io).mp (an_swap w ij)))
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd ha da).1)
  obtain ⟨z,_,short,_⟩ := rpow_total w (cd_axis w hq.1) hi
  have tally := (multiplicity_power w hq short q).1 am_refl
  obtain ⟨hz,nz⟩ := tally_input w tally
  obtain ⟨c,v,prev,_,hv,_⟩ := divisor_read_exists w hz nz
  have tq := (op_odd_prime_gap w two three (az_rotate w four two five) hq oq).1
  have tz := within_trans w tq (divisor_within w hq.1 nz ((multiplicity_support w hq tally).mpr ni))
  have lv := op_many_succ w (op_limit_strict w ht hv tz ((op_repeated_scan w hq short prev).1 ni)) four
  have free : ¬ CountDvd Q e o q e := by
    rintro ⟨a,ha,qa⟩
    exact hq.2.2.1 (factor_one w hq.1 ha qa).1
  obtain ⟨u,qv,ue⟩ := op_recurrence w hq full free
    (am_one_right w (cd_axis w (count_read_counts w scan.2).1)) ((rpow_step w short ij).mp full)
    (readings_unit w).1 prev scan
  exact pairing_below w ue (op_mul_limits w hq.1 (rc_succ ht four) tq lv tl qv)

/-- If the fixed factor is at most twelve, the remaining power
    of p must supply a prime to the reading. -/
theorem op_class_eleven_block {F I : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tl : am_mul Q e o t l x) (hi : CountPrime Q e o I) (ix : Within Q e o I x)
    (hp : CountPrime Q e o p) (pi : ¬ CountDvd Q e o p I)
    (pow : rpow_at Q e o p k a) (ia : am_mul Q e o I a n)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q j y) (nj : ¬ SameRow Q j o)
    (scan : DivisorRead Q e o y h b) (ob : ¬ CountDvd Q e o d b)
    (bn : CountDvd Q e o b n) : OPFreePeriod Q e o d p q := by
  have hd := rc_succ (count_one w) two
  obtain ⟨hy,_,hb⟩ := count_read_counts w scan.2
  have dj := (cd_decide w hd (rpow_count full)).resolve_right
    (fun miss => ob ((op_power_parity w two hq oq full scan).mpr miss))
  have pb : CountDvd Q e o p b := by
    refine (cd_decide w hp.1 hb).resolve_right ?_
    intro miss
    have ai := aq_comm w ia (cd_axis w (op_period_power_count w hp.1 pow))
    have bi := (op_base_hits w hp pow hi.1 pi ai hb).mp ⟨bn,miss⟩
    exact read_no_back w (op_class_eleven_floor w two three four five tl hq oq full nj scan dj)
      (within_trans w (divisor_within w hb hi.2.1 bi) ix)
  obtain ⟨i,je⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨z,_,prod⟩ := cd_mul w hq.1 hy
  exact ⟨i,z,op_oct_successor w two dj je,rpow_succ full je prod,
    (op_power_hit w hq hp full scan prod je).1.mpr (.inr pb)⟩

#print axioms op_class_eleven_floor
#print axioms op_class_eleven_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
