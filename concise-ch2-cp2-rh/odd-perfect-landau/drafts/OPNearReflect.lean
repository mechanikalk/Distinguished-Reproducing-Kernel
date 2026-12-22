import OPNearParents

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


/-- Reflecting in any later multiple of a nonunit divisor of
    the norm produces a later even hit. The first hit therefore
    has midpoint no greater than that multiple. -/
theorem op_near_reflect (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (hm : rc_count Q e o m) (ym : Smaller Q e o y m)
    (ha : rc_count Q e o a) (ea : Smaller Q e o e a)
    (am : CountDvd Q e o a m) (an : CountDvd Q e o a n)
    (next : OPAheadNext Q e o d y n z) (dm : am_mul Q e o d m l)
    (yz : IntrinsicSum Q y z s) : Within Q e o s l := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨i,hi,ni,yi⟩ := ym
  obtain ⟨x,mi⟩ := plus m i
  have hx := count_add w hm hi mi
  obtain ⟨j,hj,di⟩ := cd_mul w hd hi
  have yj := az_rotate w yi ((ri_double w two).mp di) mi
  have yx : Smaller Q e o y x := ⟨j,hj,aq_live w di (roc_live w (count_one w) two) ni,yj⟩
  have mm := (ri_double w two).mp dm
  have sum := az_rotate w yi (an_swap w mi) mm
  obtain ⟨b,_,xx⟩ := cd_mul w hx hx
  obtain ⟨r,be⟩ := plus b e
  have hl := count_mul w hd hm dm
  obtain ⟨u,_,jl⟩ := cd_mul w hj hl
  have cu := op_gap_difference w hy hj hx yj (an_swap w sum) yy jl xx
  have nu := bezout_translate w cu (an_swap w ce) (an_swap w be)
  have au := cd_trans w (cd_add w am am mm) ⟨j,hj,aq_comm w jl (cd_axis w hl)⟩
  have ar := cd_add w an au nu
  apply (op_shift w yz sum).mpr
  apply (op_bound w next.1 hx).resolve_right
  intro xz
  have ae := next.2.2.2.2 x b r hx (cd_add w dy ⟨i,hi,di⟩ yj) yx xz xx be a ha an ar
  exact read_no_back w ea ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ae⟩

#print axioms op_near_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
