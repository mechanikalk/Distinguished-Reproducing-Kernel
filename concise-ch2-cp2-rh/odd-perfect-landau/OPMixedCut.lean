import OPMixedPrime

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


/-- For a = r−2 > 1, the coefficient a · g^u cannot divide
    r^c. The next power r · r^c fits inside the donor reading,
    which is below twice Y. Thus 2 · r^c ≤ Y, and the signed
    comparison bounds q by 2a · (2g)^u. -/
theorem op_mixed_cut {Y W X' C G H T D' P' S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (ha : rc_count Q e o a) (ea : Smaller Q e o e a) (da : IntrinsicSum Q d a r)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y) (nj : ¬ SameRow Q j o)
    (scan : DivisorRead Q e o Y l W) (hg : rc_count Q e o g)
    (rx : rpow_at Q e o r x X') (gx : am_mul Q e o g X' W)
    (cx : Smaller Q e o c x) (pc : rpow_at Q e o r c C)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (gh : am_mul Q e o g h G) (gu : rpow_at Q e o G u H) (ah : am_mul Q e o a H T)
    (same : CongruentCount Q e o Y C T ∨ ∃ z, IntrinsicSum Q C T z ∧ CountDvd Q e o Y z)
    (dg : am_mul Q e o d g D') (pu : rpow_at Q e o D' u P') (ap : am_mul Q e o a P' S)
    (ss : IntrinsicSum Q S S z) : Within Q e o q z := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have hC := op_period_power_count w hr.1 pc
  have hY := (count_read_counts w scan.2).1
  have hX := op_period_power_count w hr.1 rx
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,ce⟩ := plus c e
  obtain ⟨A,_,rc⟩ := cd_mul w hr.1 hC
  have ax := op_cap_envelope_exp w hr.1 hr.2.1 (rpow_succ pc ce rc) rx (op_many_succ w cx ce)
  have xw := divisor_within w hX (divisor_prefix_live w hY scan.2 scan.1).2
    ⟨g,hg,aq_comm w gx (cd_axis w hX)⟩
  obtain ⟨y,_,dy⟩ := cd_mul w hd hY
  have dq := op_twice w one hq.2.1 ⟨q,hq.1,am_one_left⟩ hq.2.2.1 two
  obtain ⟨m,hm,_,wm⟩ := op_scan_ceiling w hq full scan one two dq am_one_left dy
  obtain ⟨F,dd⟩ := plus d d
  have fr := (op_shift w dd da).mpr (op_many_succ w ea two)
  obtain ⟨I,hI,dc⟩ := cd_mul w hd hC
  obtain ⟨N,_,di⟩ := cd_mul w hd hI
  have fc := am_compose w ((ri_double w two).mpr dd) dc di
  have na := op_within_mul w hC fr (aq_comm w fc (cd_axis w hC)) (aq_comm w rc (cd_axis w hC))
  have iy := op_limit_cancel w hd nd hI hY di dy
    (within_trans w na (within_trans w ax (within_trans w xw ⟨m,hm,wm⟩)))
  obtain ⟨K,_,gp,_⟩ := rpow_total w (cd_axis w hg) (rpow_count gu)
  obtain ⟨V,_,hu,_⟩ := rpow_total w (cd_axis w hh) (rpow_count gu)
  obtain ⟨J,_,du,_⟩ := rpow_total w (cd_axis w hd) (rpow_count gu)
  have hK := op_period_power_count w hg gp
  obtain ⟨B,hB,ak⟩ := cd_mul w ha hK
  have bh := am_compose w ak ((rpow_product w gh gp hu).mp gu) ah
  have bj := am_compose w ak ((rpow_product w (aq_comm w dg (cd_axis w hg)) gp du).mp pu) ap
  have miss : ¬ CountDvd Q e o B C := by
    intro bc
    obtain ⟨v,hv,av⟩ := cd_trans w (show CountDvd Q e o a B from ⟨K,hK,ak⟩) bc
    exact op_orbit_unequal w two hr ha ea da pc hv av am_refl
  obtain ⟨t,ht,tj⟩ := (rc_cases (rpow_count full)).resolve_left nj
  obtain ⟨R,_,qt,_⟩ := rpow_total w (cd_axis w hq.1) ht
  exact op_mixed_prime w two hq hh he qt ((rpow_step w qt tj).mp full) hB du hu bh bj hC
    ((ri_double w two).mp dc) iy miss same ss

#print axioms op_mixed_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
