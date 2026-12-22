import OPSevenSmall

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

/-- In the case j+1=2r the gap is (j−2)ri. The first
    factor misses r because r misses three. Hence A divides ri. -/
theorem op_seven_factor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rt : ¬ CountDvd Q e o r t)
    (pow : rpow_at Q e o r k a)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r) (lr : IntrinsicSum Q l r j)
    (hi : rc_count Q e o i) (ji : am_mul Q e o j i v)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (lv : am_mul Q e o l v n) (ig : IntrinsicSum Q i g n) (ag : CountDvd Q e o a g) :
    Within Q e o a v := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have nl : ¬ SameRow Q l o := fun lo => hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨s,hs,se⟩ := (rc_cases hl).resolve_left nl
  have dr := (op_shift w two (an_swap w le)).mpr (show Within Q e o e l from ⟨s,hs,an_swap w se⟩)
  have rj : Within Q e o r j := ⟨l,hl,an_swap w lr⟩
  obtain ⟨h,hh,dh⟩ := within_trans w dr rj
  obtain ⟨m,rr⟩ := plus r r
  have je := (rc_add_step w le (an_swap w lr)).mp rr
  have ht := az_rotate w (an_swap w dh) three je
  have rh : ¬ CountDvd Q e o r h := fun hit => rt (cd_diff w hr.1 (rc_succ hd three)
    hit (cd_add w (cd_self w hr.1) (cd_self w hr.1) rr) ht)
  obtain ⟨p,hp,ri⟩ := cd_mul w hr.1 hi
  obtain ⟨b,_,dp⟩ := cd_mul w hd hp
  obtain ⟨c,_,rv⟩ := cd_mul w hr.1 hv
  obtain ⟨x,_,rj'⟩ := cd_mul w hr.1 (count_add w hl hr.1 lr)
  obtain ⟨y,_,rh'⟩ := cd_mul w hr.1 hh
  obtain ⟨z,_,rd⟩ := cd_mul w hr.1 hd
  obtain ⟨u,_,up⟩ := cd_mul w hh hp
  have vi := ad_right w law je ji am_one_left (am_compose w ((ri_double w two).mpr rr) ri dp)
  have bg := az_rotate w (an_swap w ig) (an_swap w vi) (ad_right w law le lv am_one_left rv)
  have hu := am_compose w (aq_comm w rh' (cd_axis w hh)) ri up
  have cb := ad_right w law (ag_distrib w dh rd rh' rj')
    (am_compose w (aq_comm w rd (cd_axis w hd)) ri dp) hu (am_compose w rj' ji rv)
  have ug := law.cancel cb (an_swap w bg) am_refl
  have ap := op_power_cancel w hr pow hh hp rh (am_move w up am_refl am_refl ug) ag
  have np := aq_live w ri hr.2.1 (fun io => nv ((am_zero w ji).mpr (.inr io)))
  exact within_trans w (divisor_within w (op_period_power_count w hr.1 pow) np ap)
    (op_within_mul w hi rj (aq_comm w ri (cd_axis w hi)) (aq_comm w ji (cd_axis w hi)))

#print axioms op_seven_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
