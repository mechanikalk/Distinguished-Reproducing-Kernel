import OPDonorFive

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

/-- The predecessor of a positive power of five cannot vanish.
    Its successor is even, so an odd prime dividing either of the
    two neighbours is at most the power itself. -/
theorem op_period_five_half (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (nb : ¬ SameRow Q b o) (my : rpow_at Q e o m b y)
    (yy : am_mul Q e o y y v) (ve : CongruentCount Q e o q v e) :
    Within Q e o q y := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have hm := op_five_prime w two three four five
  have tally := (multiplicity_power w hm my m).1 am_refl
  obtain ⟨hy,ny⟩ := tally_input w tally
  obtain ⟨i,hi,ie⟩ := (rc_cases hy).resolve_left ny
  have ni : ¬ SameRow Q i o := by
    intro io
    have ey := (rc_add_zero w io).mp (an_swap w ie)
    obtain ⟨r,hr,mr⟩ := (multiplicity_support w hm tally).mpr nb
    exact hm.2.2.1 (factor_one w hm.1 hr (am_move w mr am_refl am_refl (am_rev ey))).1
  obtain ⟨z,yz⟩ := (an_group w).reversible.toProbeSum.total y e
  rcases fixed_unit_factors w hq hi ie yz yy ve with qi|qz
  · exact within_trans w (divisor_within w hq.1 ni qi) ⟨e,one,ie⟩
  have me := residue_symm (residue_add_multiple w one hd nd hd
    (op_four w two three four) (an_swap w five))
  have zd := residue_add_right w hd nd (op_unit_power w pd me my) one yz two
  have dz := residue_dvd_transport w hd (residue_symm zd) (cd_self w hd)
  exact (odd_upper w yz (divisor_within w hq.1 (roc_live w hy yz) qz)).resolve_right
    (fun eq => odd (cd_move w dz am_refl (am_rev eq)))

/-- The reading at q^4 is one plus q times the preceding reading.
    If it equals 5·p^a, the return of p at length j also forces
    five to return. At even length this bounds q² by 5^j. -/
theorem op_period_five (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (pa : rpow_at Q e o p a u) (qq : am_mul Q e o q q r)
    (fourth : rpow_at Q e o q l n) (read : DivisorRead Q e o n i x)
    (fu : am_mul Q e o m u x) (pow : rpow_at Q e o p k g)
    (power : DivisorRead Q e o g h s) (qs : CountDvd Q e o q s)
    (ke : IntrinsicSum Q k e j) (hb : rc_count Q e o b) (bb : IntrinsicSum Q b b j)
    (fv : rpow_at Q e o m j v) : Within Q e o r v := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hm := op_five_prime w two three four five
  have hv := (tally_input w ((multiplicity_power w hm fv m).1 am_refl)).1
  have xe : CongruentCount Q e o q x e := by
    obtain ⟨c,_,cube,_⟩ := rpow_total w (cd_axis w hq.1) ht
    obtain ⟨hc,nc⟩ := tally_input w ((multiplicity_power w hq cube q).1 am_refl)
    obtain ⟨i',u',prev,_,hu,_⟩ := divisor_read_exists w hc nc
    have free : ¬ CountDvd Q e o q e := by
      rintro ⟨k',hk,qk⟩
      exact hq.2.2.1 (factor_one w hq.1 hk qk).1
    have ne := am_one_right w (cd_axis w (count_read_counts w read.2).1)
    obtain ⟨y,qu,ye⟩ := op_recurrence w hq fourth free ne ((rpow_step w cube four).mp fourth)
      (readings_unit w).1 prev read
    exact residue_symm (residue_add_multiple w (count_one w) hq.1 hq.2.1 hu qu (an_swap w ye))
  have ve := op_period_three_return w hp hq pa fu xe pow power qs ke fv hv
  have nb : ¬ SameRow Q b o := fun bo => roc_live w (rpow_count pow) ke
    (am_trans (am_rev ((rc_add_zero w bo).mp bb)) bo)
  obtain ⟨y,_,my,_⟩ := rpow_total w (cd_axis w hm.1) hb
  have hy := (tally_input w ((multiplicity_power w hm my m).1 am_refl)).1
  have yy := (rpow_add_iff w my my bb).mp fv
  have qy := op_period_five_half w two three four five hq odd nb my yy ve
  obtain ⟨z,_,yq⟩ := cd_mul w hy hq.1
  exact op_target_bound w hq.1 qy qq yq (op_within_mul w hy qy yq yy)

#print axioms op_period_five_half
#print axioms op_period_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
