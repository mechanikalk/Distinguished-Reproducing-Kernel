import OPSeptGrowthDouble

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

/-- Write k = i+1. Cancelling two gives 2c < 2^i.
    Squaring gives 4c² < 4^i ≤ p^i. The final factor p restores k. -/
theorem op_sept_growth {F S L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (gg : am_mul Q e o F F g)
    (hp : rc_count Q e o p) (fp : Within Q e o F p)
    (pow : rpow_at Q e o p k a) (ke : IntrinsicSum Q k e L)
    (big : Within Q e o g L) (hc : rc_count Q e o c) (bound : Within Q e o c n)
    (sl : am_mul Q e o S L m) (square : am_mul Q e o m m n)
    (cc : am_mul Q e o c c x) (px : am_mul Q e o p x y) (ly : am_mul Q e o l y z) :
    Smaller Q e o z a := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hx := count_mul w hc hc cc
  have lp := within_trans w (show Within Q e o l F from ⟨e,one,five⟩) fp
  have np : ¬ SameRow Q p o := by
    obtain ⟨v,hv,lv⟩ := lp
    exact fun po => roc_live w ht four (ro_proper w (roc_nonnegative w hl)
      (roc_nonnegative w hv) ((ag_rows w am_refl am_refl po).mp lv)).1
  obtain ⟨i,hi,ik⟩ := op_sept_growth_predecessor w two three four five gg (rpow_count pow) ke big
  obtain ⟨u,_,du,_⟩ := rpow_total w (cd_axis w hd) hi
  have hu := op_period_power_count w hd du
  have nu := op_pow_live w (roc_live w one two) du
  obtain ⟨b,hb,dc⟩ := cd_mul w hd hc
  obtain ⟨r,_,db⟩ := cd_mul w hd hb
  obtain ⟨s,_,ds⟩ := cd_mul w hd hu
  have dd := op_four w two three four
  have lc := am_compose w dd dc db
  have rs := op_sept_growth_double w two three four five seven gg
    (rpow_succ du ik ds) ke big hc bound sl square lc
  have bu := (op_bound w hu hb).resolve_left fun ub =>
    read_no_back w rs (op_within_mul w hd ub ds db)
  obtain ⟨h,hh,lx⟩ := cd_mul w hl hx
  obtain ⟨v,hv,uu⟩ := cd_mul w hu hu
  obtain ⟨j,_,ub⟩ := cd_mul w hu hb
  have bb := aq_quad w dd cc dc dc lx
  have hj : Within Q e o h j := by
    obtain ⟨q,hq,_,bq⟩ := bu
    exact op_within_mul w hb ⟨q,hq,bq⟩ bb (aq_comm w ub (cd_axis w hb))
  have hv' := op_limit_strict w hh hv hj (op_growth_three_scale w hu nu bu ub uu)
  obtain ⟨q,_,pq,_⟩ := rpow_total w (cd_axis w hp) hi
  have vq := op_pow_base w hl ((rpow_product w dd du du).mpr uu) pq lp
  have hq := (op_bound w (op_period_power_count w hp pq) hh).resolve_left fun qh =>
    read_no_back w hv' (within_trans w vq qh)
  have ph := aq_comm w (am_compose w lx (aq_comm w px (cd_axis w hx)) ly) (cd_axis w hp)
  exact op_growth_three_scale w hp np hq ph ((rpow_step w pq ik).mp pow)

#print axioms op_sept_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
