import OPScaleRoom

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- For r, h ≥ 2 and rh=j+1, both r and h are at most j. -/
theorem op_scale_trim (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (je : IntrinsicSum Q j e m) (rr : IntrinsicSum Q r r g) (gm : Within Q e o g m) :
    Within Q e o r j := by
  obtain ⟨s,hs,se⟩ := (rc_cases hr).resolve_left nr
  obtain ⟨u,re⟩ := (an_group w).reversible.toProbeSum.total r e
  have ug := (op_shift w re rr).mpr (show Within Q e o e r from ⟨s,hs,an_swap w se⟩)
  exact (op_shift w (an_swap w re) (an_swap w je)).mp (within_trans w ug gm)

/-- Retain the exact factorization Lv−i=(j−h)ri where j+1=rh.
    When r misses h+1 it also misses j−h, so A divides ri. -/
theorem op_scale_factor (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (le : IntrinsicSum Q l e r)
    (hj : rc_count Q e o j) (hi : rc_count Q e o i) (ji : am_mul Q e o j i v)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (lv : am_mul Q e o l v n) (ig : IntrinsicSum Q i g n) (ag : CountDvd Q e o a g)
    (hh : rc_count Q e o h) (je : IntrinsicSum Q j e m) (rh : am_mul Q e o r h m)
    (he : IntrinsicSum Q h e t) (rt : ¬ CountDvd Q e o r t)
    (hj' : Within Q e o h j) (rj : Within Q e o r j) : Within Q e o a v := by
  have law := an_group w
  obtain ⟨s,hs,ds⟩ := hj'
  have st := az_rotate w (an_swap w ds) he je
  have rs : ¬ CountDvd Q e o r s := fun hit =>
    rt (cd_diff w hr.1 (rc_succ hh he) hit ⟨h,hh,rh⟩ st)
  obtain ⟨p,hp,ri⟩ := cd_mul w hr.1 hi
  obtain ⟨b,_,dp⟩ := cd_mul w hh hp
  obtain ⟨c,_,rv⟩ := cd_mul w hr.1 hv
  obtain ⟨x,_,rx⟩ := cd_mul w hr.1 hj
  obtain ⟨y,_,ry⟩ := cd_mul w hr.1 hs
  obtain ⟨u,_,up⟩ := cd_mul w hs hp
  have mi := am_compose w (aq_comm w rh (cd_axis w hh)) ri dp
  have vi := ad_right w law je ji am_one_left mi
  have bg := az_rotate w (an_swap w ig) (an_swap w vi) (ad_right w law le lv am_one_left rv)
  have hu := am_compose w (aq_comm w ry (cd_axis w hs)) ri up
  have cb := ad_right w law (ag_distrib w ds rh ry rx) mi hu (am_compose w rx ji rv)
  have ug := law.cancel cb (an_swap w bg) am_refl
  have ap := op_power_cancel w hr pow hs hp rs (am_move w up am_refl am_refl ug) ag
  have np := aq_live w ri hr.2.1 (fun io => nv ((am_zero w ji).mpr (.inr io)))
  exact within_trans w (divisor_within w (op_period_power_count w hr.1 pow) np ap)
    (op_within_mul w hi rj (aq_comm w ri (cd_axis w hi)) (aq_comm w ji (cd_axis w hi)))

#print axioms op_scale_trim
#print axioms op_scale_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
