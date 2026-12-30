import AbcLiftGain
import AbcLiftCube

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h l m p : X}

/-- Cubing the inputs of 2 + 3 = 5 gives quotient seven. A new prime
    must divide the quotient and its predecessor must be at least six.
    The two bounds force the very row of seven to be prime. -/
theorem abc_lift_seven (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l)
    (six : IntrinsicSum Q l l m) (seven : IntrinsicSum Q m e p) :
    CountPrime Q e o p := by
  have law := an_group w
  obtain ⟨a,b,_,two',three',_,pa,pb,_,cop⟩ := abc_support_example w
  have ah := law.single two' two
  have bl := law.single ((ag_rows w ah am_refl am_refl).mp three') three
  have six' := (ag_rows w bl bl am_refl).mpr six
  obtain ⟨c,n,r,point⟩ := abc_point_exists w pa.1 pb.1 pa.2.1 pb.2.1 cop
  have big : Smaller Q e o b c := ⟨a,pa.1,pa.2.1,an_swap w point.2.2.2.2.2.1⟩
  obtain ⟨x,y,z,_,_,q,_,_,_,_,_,_,_,data⟩ := abc_raised_data w point (count_one w) two' three'
  obtain ⟨k,hk,_,kq,kc⟩ := abc_lift_gain w point two' three' big (count_one w)
    (am_one_live w) two' three' data
  obtain ⟨U,V,W,T,aa,bb,ab,UV,qW⟩ := abc_lift_cube w point two' three' data
  have Wm := law.single ((ri_double w two').mp ab) six'
  have Ua := ag_distrib w three' aa (am_one_right w (cd_axis w pa.1)) ab
  have Ub := az_rotate w Ua three' ((ag_rows w Wm am_refl am_refl).mpr seven)
  have Wb := ad_right w law three' ab am_one_left bb
  have Wp := az_rotate w Wb (an_swap w Ub) (an_swap w UV)
  have qp := law.cancel (an_swap w qW) Wp am_refl
  have np := roc_live w (count_add w pb.1 pb.1 six') seven
  have kp := divisor_within w hk.1 np (cd_move w kq am_refl qp)
  obtain ⟨ax,by',out,hq,_,cq,_⟩ := data
  have kz := cd_trans w kq ⟨c,(abc_positive w point).1,aq_comm w cq (cd_axis w hq)⟩
  obtain ⟨j,hj,jk⟩ := (rc_cases hk.1).resolve_left hk.2.1
  have bj := abc_lift_order w point (count_one w) two' three' pb ax by'
    out.2.2.2.2.2.1 hk kz kc hj jk
  have odd := (abc_lift_parity w two' pb.1).mpr ⟨e,a,count_one w,two',three'⟩
  have mj := abc_lift_twice w two' pb.1 odd hj hk jk bj pb.2.2.1 six'
  have pk := abc_slope_add w mj (abc_within_self w e) seven jk
  exact (length_prime w).mp
    (tally_move w ((length_prime w).mpr hk) (count_bound_antisymm w kp pk) am_refl)

#print axioms abc_lift_seven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
