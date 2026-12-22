import OPPeakProduct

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

/-- A comparison of counting bases persists through every common
    exponent. Count the larger base by adding the supplied gap. -/
theorem op_pow_base (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (ax : rpow_at Q e o a i x) (by' : rpow_at Q e o b i y)
    (ab : Within Q e o a b) : Within Q e o x y := by
  have hb : rc_count Q e o b := by
    obtain ⟨d,hd,ad⟩ := ab
    exact count_add w ha hd ad
  refine rpow_induct ax (fun j u => ∀ v, rpow_at Q e o b j v → Within Q e o u v)
    ?_ ?_ y by'
  · intro j u jo ue v bv
    have ve := (rpow_zero_iff w (cd_axis w hb) jo).mp bv
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ue (am_rev ve))⟩
  intro j k u t ju ih jk au v bv
  obtain ⟨s,_,bs,_⟩ := rpow_total w (cd_axis w hb) (rpow_count ju)
  have hs := op_period_power_count w hb bs
  obtain ⟨g,_,ag⟩ := cd_mul w ha hs
  have tg := op_within_mul w ha (ih s bs) au ag
  have gv := op_within_mul w hs ab (aq_comm w ag (cd_axis w hs))
    (aq_comm w ((rpow_step w bs jk).mp bv) (cd_axis w hs))
  exact within_trans w tg gv

theorem op_pow_live (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (ix : rpow_at Q e o a i x) : ¬ SameRow Q x o := by
  refine rpow_induct ix (fun _ t => ¬ SameRow Q t o) ?_ ?_
  · exact fun _ _ _ te to' => am_one_live w (am_trans (am_rev te) to')
  exact fun _ _ _ _ _ prev _ step => aq_live w step na prev

theorem op_pow_positive (w : rw_marked Q e o f M D P)
    (big : Smaller Q e o e a) : ¬ SameRow Q a o := by
  intro ao
  obtain ⟨d,hd,_,ed⟩ := big
  exact am_one_live w (ro_proper w (roc_nonnegative w (count_one w)) (roc_nonnegative w hd)
    ((ag_rows w am_refl am_refl ao).mp ed)).1

/-- Multiplying a positive power by a base above the unit strictly
    increases it, including the step from exponent zero. -/
theorem op_pow_advance (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (big : Smaller Q e o e a)
    (ix : rpow_at Q e o a i x) (ax : am_mul Q e o a x y) : Smaller Q e o x y := by
  have hx := op_period_power_count w ha ix
  have nx := op_pow_live w (op_pow_positive w big) ix
  exact op_growth_three_scale w hx nx big (am_one_right w (cd_axis w hx))
    (aq_comm w ax (cd_axis w hx))

#print axioms op_pow_base
#print axioms op_pow_live
#print axioms op_pow_positive
#print axioms op_pow_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
