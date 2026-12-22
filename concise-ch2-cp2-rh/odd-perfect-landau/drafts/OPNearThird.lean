import OPNearWindow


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


/-- Write y=2q+x. The first return precedes or equals the
    reflection in 3q. Thus y+z ≤ 6q, and 2y ≤ z+3g implies
    3x ≤ 3g. This uses x<q to make the reflection later. -/
theorem op_near_third {G W : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hy : rc_count Q e o y) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (next : OPAheadNext Q e o d y n z) (dy : am_mul Q e o d y v)
    (hg : rc_count Q e o g) (tg : am_mul Q e o t g G)
    (zg : IntrinsicSum Q z G i) (vi : Within Q e o v i)
    (hq : CountPrime Q e o q) (qn : CountDvd Q e o q n) (dq : am_mul Q e o d q j)
    (hx : rc_count Q e o x) (jx : IntrinsicSum Q j x y)
    (sg : IntrinsicSum Q s G y) (sj : Within Q e o s j)
    (dbl : IntrinsicSum Q G G W) (ws : Smaller Q e o W s) : Within Q e o x g := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hj := count_mul w hd hq.1 dq
  have hG := count_mul w ht hg tg
  obtain ⟨p,sx⟩ := plus s x
  have xg := (op_shift w sx sg).mp ((op_shift w (an_swap w sx) (an_swap w jx)).mpr sj)
  have xq := (op_bound w hq.1 hx).resolve_left fun qx =>
    read_no_back w ws (within_trans w sj (op_within_mul w hd (within_trans w qx xg) dq
      ((ri_double w two).mpr dbl)))
  obtain ⟨m,hm,tq⟩ := cd_mul w ht hq.1
  have jq := ad_right w law three dq am_one_left tq
  have ym := (op_bound w hm hy).resolve_left fun my => read_no_back w xq ((op_shift w jq jx).mp my)
  obtain ⟨a,yz⟩ := plus y z
  obtain ⟨b,_,dm⟩ := cd_mul w hd hm
  have eq := (op_bound w hq.1 one).resolve_left fun qe =>
    hq.2.2.1 (count_bound_antisymm w qe (divisor_within w one hq.2.1 ⟨q,hq.1,am_one_left⟩))
  have ab := op_near_reflect w two hy ev yy ce hm ym hq.1 eq
    ⟨t,ht,aq_comm w tq (cd_axis w hq.1)⟩ qn next dm yz
  obtain ⟨u,_,ty⟩ := cd_mul w ht hy
  obtain ⟨r,yi⟩ := plus y i
  obtain ⟨L,bg⟩ := plus b G
  obtain ⟨k,_,tx⟩ := cd_mul w ht hx
  have vy := ad_right w law three dy am_one_left ty
  have ur := (op_shift w (an_swap w vy) yi).mpr vi
  have ag := bezout_translate w zg yz yi
  have rl := (op_shift w (an_swap w ag) (an_swap w bg)).mpr ab
  have tj := op_reassociate w tq
    (aq_comm w dq (cd_axis w hq.1)) (aq_comm w dm (cd_axis w hm))
  exact op_limit_cancel w ht (roc_live w hd three) hx hg tx tg
    ((op_shift w (ag_distrib w jx tj tx ty) bg).mp (within_trans w ur rl))

#print axioms op_near_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
