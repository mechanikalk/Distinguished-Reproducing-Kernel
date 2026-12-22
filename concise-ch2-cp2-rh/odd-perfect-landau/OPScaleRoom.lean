import OPSoloLandau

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


/-- If pj < cv and v ≤ Kp, cancel the same prime to get j < Kc. -/
theorem op_scale_product {K U : X} (w : rw_marked Q e o f M D P)
    (hK : rc_count Q e o K) (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hc : rc_count Q e o c) (cv : am_mul Q e o c v x) (kc : am_mul Q e o K c y)
    (bx : Smaller Q e o b x) : Smaller Q e o j y := by
  refine (op_bound w (count_mul w hK hc kc) hj).resolve_left fun yj => read_no_back w bx ?_
  obtain ⟨g,_,cu⟩ := cd_mul w hc (count_mul w hK hp.1 kp)
  have yp := am_compose w (aq_comm w kc (cd_axis w hc)) kp cu
  exact within_trans w (op_within_mul w hc vk cv cu)
    (op_within_mul w hp.1 yj (aq_comm w yp (cd_axis w hp.1)) pj)

/-- The geometric reading is below twice the power. As soon as the
    full power fits in v, its complementary factor j is below 2K. -/
theorem op_scale_twice {K U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K)
    (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (av : Within Q e o a v)
    (kd : am_mul Q e o K d y) : Smaller Q e o j y := by
  have one := count_one w
  have hd := rc_succ one two
  obtain ⟨x,hx,dv⟩ := cd_mul w hd hv
  obtain ⟨s,_,da⟩ := cd_mul w hd (op_period_power_count w hr.1 pow)
  have dr := op_twice w one hr.2.1 ⟨r,hr.1,am_one_left⟩ hr.2.2.1 two
  have bs := op_scan_ceiling w hr pow power one two dr am_one_left da
  refine op_scale_product w hK kp vk hp hj pj hd dv kd ?_
  exact (op_bound w hx (count_mul w hp.1 hj pj)).resolve_left fun xb =>
    read_no_back w bs (within_trans w (op_within_mul w hd av da dv) xb)

/-- For L=r−1 the two readings give Lpj+1=rA and A ≤ Lv.
    Comparing at L before cancellation gives pj < rv. -/
theorem op_scale_slope (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hl : rc_count Q e o l)
    (hb : rc_count Q e o b) (hv : rc_count Q e o v)
    (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y)
    (xe : IntrinsicSum Q x e y) (lv : am_mul Q e o l v n)
    (an : Within Q e o a n) (rv : am_mul Q e o r v u) :
    Smaller Q e o b u := by
  obtain ⟨s,_,rl⟩ := cd_mul w hr.1 hl
  obtain ⟨t,_,rn⟩ := cd_mul w hr.1 (count_mul w hl hv lv)
  have lu := op_reassociate w (aq_comm w rl (cd_axis w hl)) rv (am_compose w rl lv rn)
  refine (op_bound w (count_mul w hr.1 hv rv) hb).resolve_left fun ub => ?_
  exact read_no_back w ⟨e,count_one w,am_one_live w,xe⟩
    (within_trans w (op_within_mul w hr.1 an ra rn) (op_within_mul w hl ub lu lb))

#print axioms op_scale_product
#print axioms op_scale_twice
#print axioms op_scale_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
