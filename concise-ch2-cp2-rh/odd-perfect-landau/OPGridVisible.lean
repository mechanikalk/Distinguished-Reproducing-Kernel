import OPGridExponent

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

/-- For a square k, the whole visible odd part of the scan through k
    fits under a single bound. In count coordinates V³ ≤ (32k)^(2k). -/
theorem op_grid_visible (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (sixteen : am_mul Q e o l l b) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (square : am_mul Q e o n n k) (scale : am_mul Q e o b k j)
    (dj : am_mul Q e o d j g) (dk : am_mul Q e o d k i)
    (fac : OPFact Q e o k a) (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (va : CountDvd Q e o v a)
    (visible : ∀ p, CountPrime Q e o p → CountDvd Q e o p v →
      TurnRoot Q e o p ∧ Within Q e o h p)
    (cube : rpow_at Q e o v t x) (cap : rpow_at Q e o g i y) : Within Q e o x y := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hk := count_mul w hn hn square
  obtain ⟨m,hm,ln⟩ := cd_mul w hl hn
  have nm := aq_live w ln (roc_live w ht four) nn
  have mm := aq_quad w sixteen square ln ln scale
  have hj := count_mul w hm hm mm
  obtain ⟨G,W,u,z,run,hW,nW,jj,gpow,wz⟩ := op_grid_exists w hm nm mm ((ri_double w two).mp dj)
  obtain ⟨s,hs,twelve⟩ := cd_mul w ht hl
  obtain ⟨q,hq,ds⟩ := cd_mul w hd hs
  obtain ⟨c,_,qj⟩ := cd_mul w hq hj
  obtain ⟨r,hr,nr,tr,ir⟩ := op_grid_exponent w two three four twelve sixteen hk scale
    (aq_live w mm nm nm) ds qj dk jj
  have hx := op_period_power_count w hv cube
  have hy := op_period_power_count w (count_mul w hd hj dj) cap
  obtain ⟨U,_,xr,_⟩ := rpow_total w (cd_axis w hx) hr
  obtain ⟨Z,_,yr,_⟩ := rpow_total w (cd_axis w hy) hr
  have uw := op_grid_common w two three four five twelve sixteen scale fac hm nm run hW nW
    dj ds qj hv nv va visible (op_iterated_power w cube xr tr)
  have uz := within_trans w (divisor_within w (op_period_power_count w hx xr) nW uw) wz
  have zz := rpow_congr w gpow (op_iterated_power w cap yr ir) am_refl am_refl
  exact op_grid_cancel w hx hy hr nr xr yr
    (within_trans w uz ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr zz⟩)

#print axioms op_grid_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
