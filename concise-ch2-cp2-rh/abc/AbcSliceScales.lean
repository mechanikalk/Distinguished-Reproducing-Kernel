import AbcSliceCount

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

variable {C D' V J : X}

/-- The two independent choices are the label comparison s and
    the positive grouping scale D'. Neither depends on the sum. -/
theorem abc_slice_scales (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e C)
    (hs : rc_count Q e o s) (hD : rc_count Q e o D') (nD : ¬ SameRow Q D' o) :
    ∃ m p v V, am_mul Q e o h D' m ∧ am_mul Q e o s D' p ∧ IntrinsicSum Q p i v ∧
      IntrinsicSum Q v e V ∧ AbcSliceCount Q e o k l s m V := by
  have hl := rc_succ hk kl
  have hi := count_add w hl hl ll
  obtain ⟨m,hm,hDm⟩ := cd_mul w (rc_succ hi ih) hD
  obtain ⟨p,hp,sD⟩ := cd_mul w hs hD
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,pi'⟩ := plus p i
  obtain ⟨V,vV⟩ := plus v e
  exact ⟨m,p,v,V,hDm,sD,pi',vV,abc_slice_count w kl ll ih two three hD hDm sD pi'
    hm (aq_live w hDm (roc_live w hi ih) nD) (count_add w hp hi pi') vV⟩

/-- Set D'=lh and J=h². At s=2k the exponents are m=lJ and
    V=2kD'+h ≤ 2kD'+kh=kJ. Equality occurs at k=1. -/
theorem abc_slice_balance (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kk : IntrinsicSum Q k k s)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (lD : am_mul Q e o l h D') (hDm : am_mul Q e o h D' m)
    (sD : am_mul Q e o s D' p) (pi' : IntrinsicSum Q p i v) (vV : IntrinsicSum Q v e V) :
    ∃ J B, rc_count Q e o J ∧ am_mul Q e o l J m ∧ am_mul Q e o k J B ∧ Within Q e o V B := by
  have hl := rc_succ hk kl
  have hi := count_add w hl hl ll
  have hh := rc_succ hi ih
  have nh := roc_live w hi ih
  have hD := count_mul w hl hh lD
  obtain ⟨J,hJ,hhJ⟩ := cd_mul w hh hh
  obtain ⟨m',_,lm⟩ := cd_mul w hl hJ
  have lJ := am_move w lm am_refl am_refl (am_rev
    (am_assoc w lD hhJ (aq_comm w hDm (cd_axis w hD)) lm))
  obtain ⟨u,hu,iu⟩ := cd_mul w hi hh
  have law := an_group w
  have DD := ad_right w law ll lD lD iu
  have uh := ad_right w law ih iu am_one_left hhJ
  obtain ⟨r,_,kD⟩ := cd_mul w hk hD
  have rr := ad_right w law kk kD kD sD
  obtain ⟨p',_,kp⟩ := cd_mul w hk hu
  have ku := am_move w kp am_refl am_refl (law.single (ag_distrib w DD kD kD kp) rr)
  obtain ⟨t,_,kh⟩ := cd_mul w hk hh
  obtain ⟨B,_,kJ⟩ := cd_mul w hk hJ
  have ht := divisor_within w hh (aq_live w kh nk nh) ⟨k,hk,aq_comm w kh (cd_axis w hh)⟩
  exact ⟨J,B,hJ,lJ,kJ,abc_slope_add w (abc_within_self w p) ht
    ((rc_add_step w ih pi').mpr vV) (ag_distrib w uh ku kh kJ)⟩

#print axioms abc_slice_scales
#print axioms abc_slice_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
