import OPNonaRepeat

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

/-- Removing both squares leaves a reading at most twice
    the residual count, by the same complementary equations. -/
theorem op_nona_residual {N V R C : X} (w : rw_marked Q e o f M D P)
    (hN : rc_count Q e o N) (first : DivisorRead Q e o a h b)
    (na : am_mul Q e o N a u) (nb : am_mul Q e o N b z)
    (mm : IntrinsicSum Q m m z) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (rR : Within Q e o r R) (rc : am_mul Q e o r C m) (rv : am_mul Q e o R V u)
    (hc : rc_count Q e o C) (hv : rc_count Q e o V) (cc : IntrinsicSum Q C C j) :
    Within Q e o V j := by
  obtain ⟨i,_,ri⟩ := cd_mul w hr hv
  obtain ⟨y,_,ry⟩ := cd_mul w hr (count_add w hc hc cc)
  have rz := am_move w ry am_refl am_refl ((an_group w).single (ag_distrib w cc rc rc ry) mm)
  exact op_limit_cancel w hr nr hv (count_add w hc hc cc) ri rz
    (op_target_bound w hv rR ri rv (op_within_mul w hN (op_sum_bound w first) na nb))

theorem op_nona_swap (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ya : am_mul Q e o y a b) (xa : am_mul Q e o x a c) (xb : am_mul Q e o x b n) :
    am_mul Q e o y c n := by
  obtain ⟨u,_,xy⟩ := cd_mul w hx hy
  exact op_reassociate w (aq_comm w xy (cd_axis w hy)) xa (am_compose w xy ya xb)

/-- If y² ≤ 2pbV, b ≤ y and V ≤ 2C, then y ≤ p(4C). -/
theorem op_nona_cancel {C V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : rc_count Q e o p) (hy : CountPrime Q e o y) (hc : rc_count Q e o C)
    (hv : rc_count Q e o V) (yy : am_mul Q e o y y z)
    (by' : Within Q e o b y) (cc : IntrinsicSum Q C C r) (vr : Within Q e o V r)
    (bv : am_mul Q e o b V a) (pa : am_mul Q e o p a x)
    (xx : IntrinsicSum Q x x i) (zi : Within Q e o z i)
    (lc : am_mul Q e o l C g) (pg : am_mul Q e o p g j) : Within Q e o y j := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hr := count_add w hc hc cc
  have hj := count_mul w hp (count_mul w hl hc lc) pg
  obtain ⟨s,hs,yr⟩ := cd_mul w hy.1 hr
  obtain ⟨k,hk,ps⟩ := cd_mul w hp hs
  obtain ⟨m,_,dk⟩ := cd_mul w hd hk
  have xm := op_within_mul w hd (op_within_mul w hp (op_mul_limits w hy.1 hv by' vr bv yr)
    pa ps) ((ri_double w two).mpr xx) dk
  obtain ⟨u,_,pr⟩ := cd_mul w hp hr
  have yu := op_nona_swap w hp hy.1 yr pr ps
  have dg := op_reassociate w (op_four w two three four) ((ri_double w two).mpr cc) lc
  have dj := op_nona_swap w hp hd dg pr pg
  have ym := op_nona_swap w hd hy.1 yu dj dk
  exact op_limit_cancel w hy.1 hy.2.1 hy.1 hj yy ym (within_trans w zi xm)

#print axioms op_nona_residual
#print axioms op_nona_swap
#print axioms op_nona_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
