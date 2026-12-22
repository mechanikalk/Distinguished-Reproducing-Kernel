import OPTowerStep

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


/-- The two possible orbit lengths give the common bound jx ≤ 2L. -/
theorem op_tower_ratio {L : X} (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hx : rc_count Q e o x) (hk : rc_count Q e o k)
    (ke : IntrinsicSum Q k e L) (jx : am_mul Q e o j x a) (ll : IntrinsicSum Q L L b)
    (length : SameRow Q x e ∧ Within Q e o j k ∨
      (¬ SameRow Q x e) ∧ ∃ u v U', rc_count Q e o u ∧ am_mul Q e o u x v ∧
        IntrinsicSum Q u u U' ∧ Within Q e o j U' ∧ Within Q e o v L) :
    Within Q e o a b := by
  rcases length with ⟨xe,jk⟩|⟨_,u,v,U',hu,ux,uu,ju,vl⟩
  · have aj := am_congr w jx (am_one_right w (cd_axis w hj)) am_refl xe
    have jl := within_trans w jk (show Within Q e o k L from ⟨e,count_one w,ke⟩)
    exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr aj⟩
      (within_trans w jl ⟨L,rc_succ hk ke,ll⟩)
  obtain ⟨c,_,uc⟩ := cd_mul w (count_add w hu hu uu) hx
  exact op_target_bound w hx ju jx uc (op_limit_add w vl vl (ad_right w (an_group w) uu ux ux uc) ll)

/-- For positive j, s = j+1 ≤ 2j. Thus K = 2s ≤ 4j and
    V = 2K+1 ≤ 9j. The short bound x < VK gives x ≤ 36j². -/
theorem op_tower_short {E N C K T V W : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dd : am_mul Q e o d d l) (dl : am_mul Q e o d l E)
    (en : IntrinsicSum Q E e N) (nl : am_mul Q e o N l C)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (je : IntrinsicSum Q j e s)
    (ss : IntrinsicSum Q s s K) (kk : IntrinsicSum Q K K T)
    (te : IntrinsicSum Q T e V) (vk : am_mul Q e o V K W) (xw : Smaller Q e o x W)
    (jj : am_mul Q e o j j a) (ca : am_mul Q e o C a b) : Within Q e o x b := by
  have hd := rc_succ (count_one w) two
  have hl := count_mul w hd hd dd
  have hE := count_mul w hd hl dl
  have hs := rc_succ hj je
  have hK := count_add w hs hs ss
  have ej := divisor_within w (count_one w) nj ⟨j,hj,am_one_left⟩
  obtain ⟨u,_,dj⟩ := cd_mul w hd hj
  have su := (op_shift w je ((ri_double w two).mp dj)).mpr ej
  obtain ⟨p,_,lj⟩ := cd_mul w hl hj
  have kp := op_within_mul w hd su ((ri_double w two).mpr ss) (op_reassociate w dd dj lj)
  obtain ⟨q,_,Ej⟩ := cd_mul w hE hj
  have tq := op_within_mul w hd kp ((ri_double w two).mpr kk) (op_reassociate w dl lj Ej)
  obtain ⟨r,hr,Nj⟩ := cd_mul w (rc_succ hE en) hj
  have vr := op_limit_add w tq ej te (ad_right w (an_group w) en Ej am_one_left Nj)
  obtain ⟨i,hi,_,xi⟩ := xw
  exact within_trans w ⟨i,hi,xi⟩ (op_mul_limits w hr hK vr kp vk (aq_quad w nl jj Nj lj ca))

#print axioms op_tower_ratio
#print axioms op_tower_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
