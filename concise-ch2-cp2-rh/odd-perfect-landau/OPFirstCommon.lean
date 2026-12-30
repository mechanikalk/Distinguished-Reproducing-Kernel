import OPFirstLink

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


/-- The same smaller input y works at each mark. Scaling by R
    gives Ry < Rc ≤ Rq ≤ x, and the two norms meet exactly in c. -/
theorem op_first_common {R Z : X} (w : rw_marked Q e o f M D P)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (hc : CountPrime Q e o c)
    (nq : ¬ SameRow Q q o) (cq : CountDvd Q e o c q) (hy : rc_count Q e o y)
    (ht : rc_count Q e o t) (ct : am_mul Q e o c t m) (ty : Within Q e o t y)
    (yc : Smaller Q e o y c) (cop : CountCoprime Q e o t q)
    (mark : OPLogMark Q e o d b R Z o Z p q) :
    ∃ x a n j k h, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
      Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o p q n ∧
      am_mul Q e o R x j ∧ Smaller Q e o j p ∧ am_mul Q e o R q k ∧ Within Q e o k x ∧
      am_mul Q e o R y h ∧ Smaller Q e o h x ∧ Within Q e o x Z ∧ OPClean Q e o n ∧
      CountGCD Q e o m n c := by
  obtain ⟨hp,hq,x,a,n,j,k,hx,bx,_,_,dx,xp,xx,ae,pq,rx,jp,rq,kx,xz,clean,_⟩ := mark
  have qx := within_trans w (divisor_within w hq (aq_live w rq nR nq)
    ⟨R,hR,aq_comm w rq (cd_axis w hq)⟩) kx
  have gcd := op_first_link w hc hq nq cq ht ct ty yc cop hp xp pq qx
  obtain ⟨h,hh,ry⟩ := cd_mul w hR hy
  obtain ⟨g,_,rc⟩ := cd_mul w hR hc.1
  have hg := op_growth_three_scale w hR nR yc ry rc
  have gk := op_within_mul w hR (divisor_within w hc.1 nq cq) rc rq
  have hlt := (op_bound w hx hh).resolve_left fun xh =>
    read_no_back w hg (within_trans w gk (within_trans w kx xh))
  exact ⟨x,a,n,j,k,h,hx,bx,dx,xp,xx,ae,pq,rx,jp,rq,kx,ry,hlt,xz,clean,gcd⟩

#print axioms op_first_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
