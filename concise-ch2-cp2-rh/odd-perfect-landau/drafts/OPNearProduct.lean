import OPNearMargin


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


/-- Compare the first return with both reflections. If y lies
    below 2q as well as p, the square of y+z is at most 8N(y). -/
theorem op_near_product {E U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hy : rc_count Q e o y) (ey : Within Q e o e y) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (next : OPAheadNext Q e o d y n z) (yz : IntrinsicSum Q y z a)
    (hq : CountPrime Q e o q) (hp : rc_count Q e o p)
    (yp : Smaller Q e o y p) (qp : am_mul Q e o q p n)
    (dq : am_mul Q e o d q j) (yj : Smaller Q e o y j)
    (dl : am_mul Q e o d l E) (en : am_mul Q e o E n U)
    (aa : am_mul Q e o a a b) : Within Q e o b U := by
  have one := count_one w
  have hd := rc_succ one two
  have ha := count_add w hy next.1 yz
  have hj := count_mul w hd hq.1 dq
  have eq := (op_bound w hq.1 one).resolve_left fun qe =>
    hq.2.2.1 (count_bound_antisymm w qe (divisor_within w one hq.2.1 ⟨q,hq.1,am_one_left⟩))
  obtain ⟨u,hu,dj⟩ := cd_mul w hd hj
  obtain ⟨v,_,dp⟩ := cd_mul w hd hp
  have au := op_near_reflect w two hy ev yy ce hj yj hq.1 eq
    ⟨d,hd,aq_comm w dq (cd_axis w hq.1)⟩ ⟨p,hp,qp⟩ next dj yz
  have av := op_near_reflect w two hy ev yy ce hp yp hp (op_limit_strict w one hp ey yp)
    (cd_self w hp) ⟨q,hq.1,aq_comm w qp (cd_axis w hp)⟩ next dp yz
  have lq := am_compose w (op_four w two three four) dq dj
  exact op_mul_limits w hu ha au av aa
    (aq_quad w lq dp (aq_comm w dl (cd_axis w (rc_succ (rc_succ hd three) four))) qp en)

#print axioms op_near_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
