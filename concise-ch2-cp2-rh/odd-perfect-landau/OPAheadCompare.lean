import OPAheadSplit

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

/-- Put j = 2q and k = 3h. If j = k + r with r positive, then
    jp = 8h² + 2 ≤ k² + kr = jk, since kr ≥ k ≥ 2.
    Cancelling the positive j gives the second comparison. -/
theorem op_ahead_compare (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (hy : rc_count Q e o y)
    (dh : am_mul Q e o d h y) (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (hq : rc_count Q e o q) (hp : rc_count Q e o p) (qp : am_mul Q e o q p n)
    (dq : am_mul Q e o d q j) (th : am_mul Q e o t h k) :
    Within Q e o j k ∨ Within Q e o p k := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hj := count_mul w hd hq dq
  have hk := count_mul w ht hh th
  rcases op_bound w hj hk with jk|kj
  · exact .inl jk
  have nj : ¬ SameRow Q j o := fun jo =>
    read_no_back w kj ⟨k,hk,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  obtain ⟨r,hr,nr,kr⟩ := kj
  obtain ⟨m,_,km⟩ := cd_mul w hk hr
  obtain ⟨v,_,kk⟩ := cd_mul w hk hk
  obtain ⟨s,_,ks⟩ := cd_mul w hk hj
  have nk := aq_live w th (roc_live w hd three) nh
  have tk := divisor_within w ht nk ⟨h,hh,th⟩
  have dm := within_trans w (show Within Q e o d t from ⟨e,count_one w,three⟩)
    (within_trans w tk (divisor_within w hk (aq_live w km nk nr) ⟨r,hr,km⟩))
  obtain ⟨l,four⟩ := (an_group w).reversible.toProbeSum.total t e
  obtain ⟨a,_,tt⟩ := cd_mul w ht ht
  obtain ⟨b,_,dl⟩ := cd_mul w hd (rc_succ ht four)
  obtain ⟨x,hx,square⟩ := cd_mul w hh hh
  have lx := aq_quad w dh dh (op_four w two three four) square yy
  have ax := aq_quad w th th tt square kk
  have hc := count_mul w hy hy yy
  obtain ⟨u,_,dc⟩ := cd_mul w hd hc
  obtain ⟨z,_,dn⟩ := cd_mul w hd (rc_succ hc ce)
  have uv : Within Q e o u v := ⟨x,hx,ad_right w (an_group w)
    (op_nona_eight w two three four tt dl) (am_compose w dl lx dc) am_one_left ax⟩
  have ud := ag_distrib w ce dc (am_one_right w (cd_axis w hd)) dn
  have zs := op_limit_add w uv dm ud (ag_distrib w kr kk km ks)
  exact .inr (op_limit_cancel w hj nj hp hk (am_compose w dq qp dn)
    (aq_comm w ks (cd_axis w hj)) zs)

#print axioms op_ahead_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
