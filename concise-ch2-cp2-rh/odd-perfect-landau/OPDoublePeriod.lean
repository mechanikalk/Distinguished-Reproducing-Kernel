import OPDoubleSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At length j = k+1, the hit of s on the sum for p^k makes
    p^a return to one modulo s. Since d·p^a = s+1, the product
    also returns, forcing d^j to return at that same length. -/
theorem op_double_period_return (w : rw_marked Q e o f M D P)
    (hs : CountPrime Q e o s) (hp : CountPrime Q e o p)
    (pa : rpow_at Q e o p a u) (sx : IntrinsicSum Q s e x) (du : am_mul Q e o d u x)
    (pow : rpow_at Q e o p k g) (power : DivisorRead Q e o g h b)
    (sb : CountDvd Q e o s b) (ke : IntrinsicSum Q k e j)
    (dv : rpow_at Q e o d j v) (hv : rc_count Q e o v) : CongruentCount Q e o s v e := by
  obtain ⟨z,_,pg⟩ := cd_mul w hp.1 (count_read_counts w power.2).1
  have ze := (op_power_hit w hp hs pow power pg ke).1.mpr (.inr sb)
  obtain ⟨c,hc,uc,ce⟩ := op_local_iterate w hs.1 hs.2.1 (rpow_succ pow ke pg) ze pa
  have xe := residue_symm (residue_add_multiple w (count_one w) hs.1 hs.2.1 (count_one w)
    (am_one_right w (cd_axis w hs.1)) (an_swap w sx))
  obtain ⟨y,_,vc⟩ := cd_mul w hv hc
  have ye := op_unit_power w hs xe ((rpow_product w du dv uc).mpr vc)
  have yv := residue_mul_right w hs.1 hs.2.1 ce hv (aq_comm w vc (cd_axis w hc)) am_one_left
  exact residue_trans w hs.1 (residue_symm yv) ye

/-- Write v = s·u+1. When s is one modulo four and v is a
    multiple of four, u+1 is a positive multiple of four as well.
    Thus u is at least three, and v exceeds 3s. -/
theorem op_double_period_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hs : CountPrime Q e o s)
    (se : CongruentCount Q e o l s e) (ve : CongruentCount Q e o s v e)
    (lv : CountDvd Q e o l v) (ts : am_mul Q e o t s n) : Smaller Q e o n v := by
  have one := count_one w
  have ht := rc_succ (rc_succ one two) three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,hi,ie⟩ := (rc_cases hs.1).resolve_left hs.2.1
  have ni : ¬ SameRow Q i o := fun io => hs.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  obtain ⟨u,m,hu,su,me⟩ := (count_class_quotient w hs.1 hs.2.1 one ⟨i,hi,ni,an_swap w ie⟩).mp ve
  obtain ⟨z,ue⟩ := plus u e
  have mu := residue_mul_right w hl nl se hu su am_one_left
  have lz := residue_dvd_transport w hl (residue_add_right w hl nl mu one me ue) lv
  have tu := (op_shift w (an_swap w four) (an_swap w ue)).mp
    (divisor_within w hl (roc_live w hu ue) lz)
  obtain ⟨g,hg,ng⟩ := op_within_mul w hs.1 tu (aq_comm w ts (cd_axis w hs.1)) su
  obtain ⟨r,ge⟩ := plus g e
  exact ⟨r,rc_succ hg ge,roc_live w hg ge,az_rotate w ng ge me⟩

/-- If s+1 is twice a power of p and s divides the divisor sum
    for p^k, the return of two at k+1 gives 3s < 2^(k+1)
    whenever s is one modulo four and k is at least two. -/
theorem op_double_period (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hs : CountPrime Q e o s)
    (se : CongruentCount Q e o l s e) (hp : CountPrime Q e o p)
    (pa : rpow_at Q e o p a u) (sx : IntrinsicSum Q s e x) (du : am_mul Q e o d u x)
    (pow : rpow_at Q e o p k g) (power : DivisorRead Q e o g h b)
    (sb : CountDvd Q e o s b) (dk : Within Q e o d k) (ke : IntrinsicSum Q k e j)
    (dv : rpow_at Q e o d j v) (ts : am_mul Q e o t s n) : Smaller Q e o n v := by
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have tv := (multiplicity_power w pd dv d).1 am_refl
  have dl := rpow_succ (rpow_one w (cd_axis w hd)) two (op_four w two three four)
  have lv := (multiplicity_power_test w pd tv dl).mpr (within_trans w dk ⟨e,count_one w,ke⟩)
  have ve := op_double_period_return w hs hp pa sx du pow power sb ke dv (tally_input w tv).1
  exact op_double_period_gap w two three four hs se ve lv ts

#print axioms op_double_period_return
#print axioms op_double_period_gap
#print axioms op_double_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
