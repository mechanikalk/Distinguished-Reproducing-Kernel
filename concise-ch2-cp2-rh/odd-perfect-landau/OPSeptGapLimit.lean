import OPSeptGap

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

variable {S A B Y W V U N F : X}

/-- If q is at most twice S, the gap Sr is at most twice
    the square of S. Otherwise twice Sr is bounded by q²
    and thus by Y. In either case Sr is at most x. -/
theorem op_sept_gap_scale (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o S) (hr : rc_count Q e o r) (re : IntrinsicSum Q r e q)
    (sr : am_mul Q e o S r F) (xf : IntrinsicSum Q x F g) (yg : Within Q e o Y g)
    (ss : am_mul Q e o S S a) (dbl : IntrinsicSum Q a a b) (low : Within Q e o b x)
    (qq : am_mul Q e o q q c) (high : Within Q e o c Y) : Within Q e o F x := by
  have hq := rc_succ hr re
  have rq : Within Q e o r q := ⟨e,count_one w,re⟩
  obtain ⟨d,sd⟩ := (an_group w).reversible.toProbeSum.total S S
  have hd := count_add w hs hs sd
  rcases op_bound w hq hd with qd|dq
  · obtain ⟨t,_,st⟩ := cd_mul w hs hd
    have tb := (an_group w).single (ag_distrib w sd ss ss st) dbl
    exact within_trans w (op_within_mul w hs (within_trans w rq qd) sr
      (am_move w st am_refl am_refl tb)) low
  obtain ⟨i,hi,_,di⟩ := dq
  obtain ⟨t,_,dr⟩ := cd_mul w hd hr
  have ff := ad_right w (an_group w) sd sr sr dr
  have tc := op_mul_limits w hq hr (show Within Q e o d q from ⟨i,hi,di⟩) rq dr qq
  exact (op_shift w ff (an_swap w xf)).mp (within_trans w tc (within_trans w high yg))

theorem op_sept_gap_limit (w : rw_marked Q e o f M D P)
    (hS : CountPrime Q e o S)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k A) (first : DivisorRead Q e o A i B)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y) (second : DivisorRead Q e o Y l W)
    (hV : rc_count Q e o V) (sb : am_mul Q e o S B N) (div : CountDvd Q e o Y N)
    (wv : am_mul Q e o W V U) (sa : am_mul Q e o S A U) (pV : am_mul Q e o p V x)
    (ss : am_mul Q e o S S a) (dbl : IntrinsicSum Q a a b) (low : Within Q e o b x)
    (qq : am_mul Q e o q q c) (high : Within Q e o c Y) (xx : IntrinsicSum Q x x z) :
    Within Q e o Y z := by
  obtain ⟨r,F,g,hr,re,sr,xf,_,yg⟩ := op_sept_gap w hS hp pow first hq full second hV sb div wv sa pV
  have fx := op_sept_gap_scale w hS.1 hr re sr xf yg ss dbl low qq high
  exact within_trans w yg ((op_shift w xf xx).mpr fx)

#print axioms op_sept_gap_scale
#print axioms op_sept_gap_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
