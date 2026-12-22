import OPGridEven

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

/-- Split the actual factorial. Keep every unavailable factor,
    then compare both remaining factors to their respective bounds. -/
theorem op_grid_partition {Y U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (sixteen : am_mul Q e o l l b) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (square : am_mul Q e o n n k) (scale : am_mul Q e o b k j)
    (dj : am_mul Q e o d j g) (dk : am_mul Q e o d k i)
    (fac : OPFact Q e o k a) (hz : rc_count Q e o z) (za : Within Q e o z a)
    (cubeZ : rpow_at Q e o z t U) (powX : rpow_at Q e o d k x)
    (cubeX : rpow_at Q e o x t y) (cap : rpow_at Q e o g i Y) :
    ∃ c r s u, OPSilent Q e o c ∧ CountDvd Q e o c a ∧ rpow_at Q e o c t r ∧
      am_mul Q e o r y s ∧ am_mul Q e o s Y u ∧ Within Q e o U u := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have ha := (op_row_counts w fac).2
  obtain ⟨c,B,v,q,m,hc,tq,pow,hB,_,hv,nv,cb,mv,support⟩ :=
    op_grid_split w two three four five ha (op_band_all w fac).1
  have hm := count_mul w hc.1 hB cb
  have va : CountDvd Q e o v a := ⟨m,hm,aq_comm w mv (cd_axis w hv)⟩
  obtain ⟨V,_,vt,_⟩ := rpow_total w (cd_axis w hv) ht
  have vy := op_grid_visible w two three four five sixteen hn nn square scale dj dk
    fac hv nv va support vt cap
  obtain ⟨r,_,ct,_⟩ := rpow_total w (cd_axis w hc.1) ht
  obtain ⟨b',_,bt,_⟩ := rpow_total w (cd_axis w hB) ht
  obtain ⟨m',_,mt,_⟩ := rpow_total w (cd_axis w hm) ht
  obtain ⟨a',_,at',_⟩ := rpow_total w (cd_axis w ha) ht
  have hr := op_period_power_count w hc.1 ct
  obtain ⟨s,hs,ry⟩ := cd_mul w hr (op_period_power_count w (op_period_power_count w hd powX) cubeX)
  have hg := count_mul w hd (count_mul w (count_mul w hl hl sixteen) (rpow_count powX) scale) dj
  obtain ⟨u,_,sy⟩ := cd_mul w hs (op_period_power_count w hg cap)
  have by' := op_pow_base w hB bt cubeX (op_grid_even w two fac tq pow powX)
  have ms := op_within_mul w hr by' ((rpow_product w cb ct bt).mp mt) ry
  have au := op_mul_limits w hs (op_period_power_count w hv vt) ms vy
    ((rpow_product w mv mt vt).mp at') sy
  exact ⟨c,r,s,u,hc,cd_trans w ⟨B,hB,cb⟩ ⟨v,hv,mv⟩,ct,ry,sy,
    within_trans w (op_pow_base w hz cubeZ at' za) au⟩

#print axioms op_grid_partition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
