import OPSquareLength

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

/-- The double scan σ(m) = p^k, σ(p^k) = 2m is impossible at
    odd m and odd p for k at least two. The first scan makes m a
    square. Its return bounds m by (k+1)², below the second scan. -/
theorem op_pure_scan (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (big : Within Q e o d k)
    (base : DivisorRead Q e o m j a) (odd : ¬ CountDvd Q e o d m)
    (power : DivisorRead Q e o a h b) : ¬ IntrinsicSum Q m m b := by
  intro mm
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hm := (count_read_counts w base.2).1
  have dm := (ri_double w two).mpr mm
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    odd (op_unscale w nd hd (op_four w two three four) dm lb)
  have pe := (op_both_classes w two three four hp op' pow power ⟨m,hm,dm⟩ miss).1
  have ne : ¬ SameRow Q p d := fun pd => op' (cd_move w (cd_self w hd) am_refl (am_rev pd))
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
        fun _ _ hi hj => factor_two w hi hj two⟩
  have oa : ¬ CountDvd Q e o d a := fun da =>
    (multiplicity_support w pd ((multiplicity_power w hp pow d).2 ne)).mp da am_refl
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base odd).mp oa
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,five⟩ := plus l e
  obtain ⟨i,ki⟩ := plus k e
  have hi := rc_succ (rpow_count pow) ki
  have ni := roc_live w (rpow_count pow) ki
  obtain ⟨x,_,ii⟩ := cd_mul w hi hi
  obtain ⟨s,xx⟩ := plus x x
  have mx := divisor_within w hm (aq_live w ii ni ni)
    (op_square_length w two hp pow base power mm odd hy yy ki ii)
  have bs := op_within_mul w hd mx dm ((ri_double w two).mpr xx)
  have sa := op_power_growth w two three four five hp.1
    (op_turn_size w two three four five hp pe) pow ki ii xx big
  exact read_no_back w sa (within_trans w (op_sum_bound w power) bs)

/-- When a maximal power a is removed, the complementary reading
    cannot equal a. The single prime case uses the third prime. -/
theorem op_not_equal_power (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) :
    ¬ SameRow Q u a := by
  intro ua
  have pu := rpow_move w pow am_refl am_refl (am_rev ua)
  have um := am_move w am (am_rev ua) am_refl am_refl
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  have nu := (divisor_prefix_live w hm base.2 base.1).2
  obtain ⟨h,b,power,_⟩ := divisor_read_exists w hu nu
  have bu := (op_chain_product w hp pu free um power base read).2
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨x,uz,_⟩ := am_total w (cd_axis w hu) z
  have xs := (an_group w).single (ag_distrib w mm um um uz) perfect
  have zb := (am_cancel w nu uz (aq_comm w bu (cd_axis w hu))).mpr xs
  have mb := (ag_rows w am_refl am_refl zb).mp mm
  have om : ¬ CountDvd Q e o d m := fun dm => odd
    (cd_trans w dm ⟨u,hu,aq_comm w um (cd_axis w hm)⟩)
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ue := rpow_congr w pu (rpow_zero (cd_axis w hp.1)) am_refl ko
    have be := (divisor_read_unique w power (readings_unit w).1 ue).2
    exact even_predecessor_live w ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ⟨m,hm,(ag_rows w am_refl am_refl be).mp mb⟩ am_refl
  have pn := cd_trans w ((multiplicity_support w hp ((multiplicity_power w hp pu p).1 am_refl)).mpr nk)
    (show CountDvd Q e o u n from ⟨m,hm,um⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  obtain ⟨g,hg,ge⟩ := (rc_cases (rpow_count pu)).resolve_left nk
  rcases rc_cases hg with go|⟨v,hv,ve⟩
  · have ke := am_rev ((rc_add_zero w go).mp (an_swap w ge))
    have up := rpow_congr w pu (rpow_one w (cd_axis w hp.1)) am_refl ke
    have pm := am_move w um up am_refl am_refl
    exact op_complement w two read odd perfect hp base pm
      ⟨hu,nu,fun ue => hp.2.2.1 (am_trans (am_rev up) ue),
        fun i l hi hl il => hp.2.2.2 i l hi hl (am_move w il am_refl am_refl up)⟩
  have dk : Within Q e o d k := ⟨v,hv,an_swap w (az_rotate w ve two ge)⟩
  exact op_pure_scan w two three four hp op' pu dk base om power mb

#print axioms op_pure_scan
#print axioms op_not_equal_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
