import OPClassDoubling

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

/-- At exponent r = 8R with R a power of two and even base a,
    the power class modulus m = 4r divides x = a^r. The square of
    every quotient is again a multiple of m. -/
theorem op_class_forced (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (ha : rc_count Q e o a) (da : CountDvd Q e o d a)
    (pow : rpow_at Q e o d k b) (db : am_mul Q e o d b j)
    (dj : am_mul Q e o d j i) (di : am_mul Q e o d i r)
    (ax : rpow_at Q e o a r x) (lr : am_mul Q e o l r m) :
    CountDvd Q e o m x ∧
    ∀ v u, rc_count Q e o v → am_mul Q e o m v x → am_mul Q e o v v u → CountDvd Q e o m u := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hb := op_period_power_count w hd pow
  have nb : ¬ SameRow Q b o := by
    refine rpow_induct pow (fun _ z => ¬ SameRow Q z o) ?_ ?_
    · exact fun _ _ _ ze zo => am_one_live w (am_trans (am_rev ze) zo)
    exact fun _ _ _ _ _ ih _ prod => aq_live w prod nd ih
  have hj := count_mul w hd hb db
  have hi := count_mul w hd hj dj
  have hr := count_mul w hd hi di
  have nr := aq_live w di nd (aq_live w dj nd (aq_live w db nd nb))
  have dd := op_four w two three four
  have nl := aq_live w dd nd nd
  have nm := aq_live w lr nl nr
  obtain ⟨p,_,ap,_⟩ := rpow_total w (cd_axis w ha) hb
  obtain ⟨q,_,aq,_⟩ := rpow_total w (cd_axis w ha) hj
  obtain ⟨z,_,az,_⟩ := rpow_total w (cd_axis w ha) hi
  have hp := op_period_power_count w ha ap
  have hq := op_period_power_count w ha aq
  have hz := op_period_power_count w ha az
  have pp := (rpow_add_iff w ap ap ((ri_double w two).mp db)).mp aq
  have qq := (rpow_add_iff w aq aq ((ri_double w two).mp dj)).mp az
  have zz := (rpow_add_iff w az az ((ri_double w two).mp di)).mp ax
  have jp := op_class_doubling w two ha da pow ap db
  have dp := cd_trans w (show CountDvd Q e o d j from ⟨b,hb,db⟩) jp
  have iq := op_pair_dvd w hj hp dp jp dj pp
  have lq := op_pair_dvd w hd hp dp dp dd pp
  obtain ⟨g,hg,dr⟩ := cd_mul w hd hr
  have gz := op_pair_dvd w hi hq lq iq (am_compose w dd di dr) qq
  obtain ⟨h,_,gg⟩ := cd_mul w hg hg
  obtain ⟨s,_,rr⟩ := cd_mul w hr hr
  have mr := am_compose w lr rr (aq_quad w dr dr dd rr gg)
  have hx := op_pair_dvd w hg hz gz gz gg zz
  have mx := cd_trans w (show CountDvd Q e o m h from ⟨r,hr,mr⟩) hx
  have lr' := am_compose w dd dj di
  refine ⟨mx,?_⟩
  intro v u hv mv vv
  have rv := op_unscale w nm hr mr mv hx
  have lv := cd_trans w (show CountDvd Q e o l r from ⟨j,hj,lr'⟩) rv
  exact op_pair_dvd w hr hv lv rv lr vv

#print axioms op_class_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
