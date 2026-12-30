import ThermalThreshold
import RHShellLimit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

/-- Recover the exponent product on rows directly by power induction. -/
theorem thermal_iterate (w : rw_marked Q e o f M D P)
    (xa : rpow_at Q e o x a y) (yb : rpow_at Q e o y b z)
    (ab : am_mul Q e o a b c) : rpow_at Q e o x c z := by
  have ra := ad_axis w ab
  refine rpow_induct yb (fun j v => ∀ k, am_mul Q e o a j k → rpow_at Q e o x k v)
    ?_ ?_ c ab
  · intro j v jo ve k ak
    exact rpow_null xa.1 ((am_zero w ak).mpr (.inr jo)) ve
  intro j l u v _ ih jl yu k al
  obtain ⟨i,aj,_⟩ := am_total w ra j
  exact rpow_add w xa (ih i aj) (an_swap w (ag_distrib w jl aj (am_one_right w ra) al)) yu

/-- For any base above two, its power is strictly above the exponent.
    The step compares j+1 with y+y, then y+y with x y. -/
theorem thermal_dominate (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (tx : ro_less Q e o t x)
    (pow : rpow_at Q e o x m v) : ro_less Q e o m v := by
  have ex := ro_trans w (roc_next w two) tx
  refine rpow_induct pow (fun j y => ro_less Q e o j y) ?_ ?_
  · intro j y jo ye
    exact ro_lt_rows w ((ro_pos_iff w).mp (ro_unit w)) (am_rev jo) (am_rev ye)
  intro j k y z prev ih jk xy
  rcases ro_cases w j with jo|nj
  · have ek := (rc_add_zero w jo).mp (an_swap w jk)
    exact ro_lt_rows w (rpow_above w ex (rpow_succ prev jk xy) (roc_live w (rpow_count prev) jk)) ek am_refl
  obtain ⟨g,pg,jg⟩ := ih
  obtain ⟨h,ph,eh⟩ := rpow_above w ex prev nj
  obtain ⟨l,gh⟩ := (an_group w).reversible.toProbeSum.total g h
  obtain ⟨u,yy⟩ := (an_group w).reversible.toProbeSum.total y y
  have ku := raq_medial w jg eh jk gh yy
  have ty := (ri_double w two).mpr yy
  have py := ro_rise w ph.1 (ro_unit w) (an_swap w eh)
  have uz := (ro_dilate w py (aq_comm w ty (rpow_axis w prev))
    (aq_comm w xy (rpow_axis w prev))).mp tx
  exact ro_trans w ⟨l,ro_rise w pg.1 ph gh,ku⟩ uz

/-- Every actual output has a diagonal above two, including the
    first output at the origin. -/
theorem thermal_floor (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e t) (ky : K y y x) (kd : K x x d) :
    ro_less Q e o t d := by
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨v,ev,nv,_⟩ := thermal_output w k' ky xx
  obtain ⟨h,plus,c,hh,hc⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
  have er := (shell_equations (m:=o) w xx).1.mp plus
  have tv := an_swap w (az_rotate w (an_swap w ev) two (an_swap w er))
  have ph := compact_positive w plus
  have pr := ro_rise w nv (ro_unit w) (an_swap w ev)
  have high : ro_less Q e o e h := ⟨r,pr,er⟩
  have hc' := (ro_dilate w ph (am_one_right w (ad_axis w hh)) hh).mp high
  have ch := aq_comm w hc (am_closed w hh (ad_axis w hh))
  have cd := (ro_dilate w (ro_times w ph ph hh) (am_one_right w (ad_axis w ch)) ch).mp high
  exact shell_below w tv nv (ro_trans w hc' cd)

/-- A single witness M < D^k suffices at every ratio with 2kb < a.
    The comparison uses the original amplitude and clears the denominator. -/
theorem thermal_cooling (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (kd : K x x d) (ed : ro_less Q e o e d) (pm : ro_positive Q e o m)
    (dk : rpow_at Q e o d k h) (mh : ro_less Q e o m h)
    (kk : IntrinsicSum Q k k n) (nb : ¬ SameRow Q b o)
    (prod : am_mul Q e o n b c) (ca : ro_less Q e o c a)
    (amp : Amplitude Q e o K x o p) (mb : rpow_at Q e o m b v)
    (pa : rpow_at Q e o p a u) (vu : am_mul Q e o v u s) : ro_less Q e o s e := by
  obtain ⟨pp,g,pg,gd⟩ := (thermal_amplitude w k' kd).2 p amp
  obtain ⟨B,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  have cb := rpow_count mb
  have cB := count_add w cb cb bb
  have live := (ro_rise w (roc_nonnegative w cb) ⟨roc_nonnegative w cb,nb⟩ bb).2
  have rk := am_star_axis w (rc_self w (rpow_count dk))
  obtain ⟨i,kb,_⟩ := am_total w rk b
  obtain ⟨l,kl,_⟩ := am_total w rk B
  have lc := (an_group w).single (ag_distrib w bb kb kb kl) (ad_right w (an_group w) kk kb kb prod)
  obtain ⟨V,_,mB,_⟩ := rpow_total w mb.1 cB
  obtain ⟨U,_,da,_⟩ := rpow_total w dk.1 (rpow_count pa)
  obtain ⟨j,_,hB,_⟩ := rpow_total w (rpow_axis w dk) cB
  have dc := thermal_iterate w dk hB (am_move w kl am_refl am_refl lc)
  exact (thermal_square_test w pm pp pg gd bb mb pa vu mB da).mpr
    (ro_trans w (thermal_power_lt w pm mh mB hB live) (rpow_increasing w ed dc da ca))

#print axioms thermal_iterate
#print axioms thermal_dominate
#print axioms thermal_floor
#print axioms thermal_cooling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
