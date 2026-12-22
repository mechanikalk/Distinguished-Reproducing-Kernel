import OPCleanGather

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

/-- Raising both copies of i by one leaves room for the
    successor of any k below or equal to their sum. -/
theorem op_cap_short_double {L J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ke : IntrinsicSum Q k e L)
    (ii : IntrinsicSum Q i i s) (ks : Within Q e o k s)
    (ie : IntrinsicSum Q i e J) (jj : IntrinsicSum Q J J x) :
    Within Q e o L x :=
  op_limit_add w ks ⟨e,count_one w,two⟩ ke (raq_medial w ie ie ii two jj)

/-- If L ≤ 2J and 2v² ≤ J then 2(vL)² ≤ 4J³.
    The same two products give both readings of each side. -/
theorem op_cap_short_cube {L J Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (vv : am_mul Q e o v v a)
    (da : am_mul Q e o d a b) (hL : rc_count Q e o L) (hJ : rc_count Q e o J)
    (dj : am_mul Q e o d J x) (lx : Within Q e o L x) (bj : Within Q e o b J)
    (vl : am_mul Q e o v L r) (rr : am_mul Q e o r r y) (yy : IntrinsicSum Q y y Z)
    (jj : am_mul Q e o J J m) (cube : am_mul Q e o J m n) (lc : am_mul Q e o l n z) :
    Within Q e o Z z := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hx := count_mul w hd hJ dj
  have hm := count_mul w hJ hJ jj
  have hn := count_mul w hJ hm cube
  obtain ⟨u,hu,ll⟩ := cd_mul w hL hL
  obtain ⟨g,_,lm⟩ := cd_mul w hl hm
  have bu := am_compose w da (aq_quad w vl vl vv ll rr) ((ri_double w two).mpr yy)
  have xx := aq_quad w (op_four w two three four) jj dj dj lm
  have ug := op_mul_limits w hx hL lx lx ll xx
  have jg := op_reassociate w cube (aq_comm w lm (cd_axis w hm)) (aq_comm w lc (cd_axis w hn))
  exact op_mul_limits w hJ hu bj ug bu jg

#print axioms op_cap_short_double
#print axioms op_cap_short_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
