import OPAheadGap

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


/-- Translating the input by twice any nonunit divisor q of
    its norm gives another even input with a shared divisor. -/
theorem op_ahead_translate (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (ev : CountDvd Q e o d x)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (hq : rc_count Q e o q) (eq : Smaller Q e o e q) (qn : CountDvd Q e o q n)
    (next : OPAheadNext Q e o d x n z) (dq : am_mul Q e o d q j)
    (xj : IntrinsicSum Q x j y) : Within Q e o z y := by
  have one := count_one w
  have hd := rc_succ one two
  have hj := count_mul w hd hq dq
  have hy := count_add w hx hj xj
  have nq := op_pow_positive w eq
  have xy : Smaller Q e o x y := ⟨j,hj,aq_live w dq (roc_live w one two) nq,xj⟩
  obtain ⟨a,_,yy⟩ := cd_mul w hy hy
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have same := residue_add_multiple w hx hq nq hd (aq_comm w dq (cd_axis w hq)) xj
  have nb := residue_add_right w hq nq (residue_mul w hq nq same same xx yy) one ce ae
  have qb := residue_dvd_transport w hq nb qn
  apply (op_bound w next.1 hy).resolve_right
  intro yz
  have qe := next.2.2.2.2 y a b hy (cd_add w ev ⟨q,hq,dq⟩ xj) xy yz yy ae q hq qn qb
  exact read_no_back w eq ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr qe⟩

/-- When p exceeds R times x, multiplying by q gives Rqx below
    the successor of x². Thus Rq ≤ x, bounding the first gap. -/
theorem op_ahead_upper {R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (ev : CountDvd Q e o d x) (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (eq : Smaller Q e o e q)
    (pq : am_mul Q e o p q n) (next : OPAheadNext Q e o d x n z)
    (dq : am_mul Q e o d q j) (xj : IntrinsicSum Q x j y)
    (hR : rc_count Q e o R) (rx : am_mul Q e o R x u) (up : Smaller Q e o u p)
    (xg : IntrinsicSum Q x g z) (rg : am_mul Q e o R g v) (dx : am_mul Q e o d x l) :
    Within Q e o z y ∧ Within Q e o v l := by
  have qp := aq_comm w pq (cd_axis w hq)
  have zy := op_ahead_translate w two hx ev xx ce hq eq ⟨p,hp,qp⟩ next dq xj
  refine ⟨zy,?_⟩
  have hu := count_mul w hR hx rx
  obtain ⟨a,_,qu⟩ := cd_mul w hq hu
  have an := op_growth_three_scale w hq (op_pow_positive w eq) up qu qp
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have ac := (op_shift w (an_swap w ae) (an_swap w ce)).mp (op_many_succ w an ae)
  obtain ⟨k,hk,rq⟩ := cd_mul w hR hq
  have xk := op_reassociate w (aq_comm w rx (cd_axis w hx)) rq (aq_comm w qu (cd_axis w hu))
  have kx := op_limit_cancel w hx nx hk hx xk xx ac
  obtain ⟨s,_,rj⟩ := cd_mul w hR (count_mul w (rc_succ (count_one w) two) hq dq)
  have ks := ag_distrib w ((ri_double w two).mp dq) rq rq rj
  exact within_trans w (op_within_mul w hR ((op_shift w xg xj).mp zy) rg rj)
    (op_limit_add w kx kx ks ((ri_double w two).mp dx))

#print axioms op_ahead_translate
#print axioms op_ahead_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
