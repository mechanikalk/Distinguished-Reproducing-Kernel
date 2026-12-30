import OPAheadCompare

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


/-- Reflect y in a counted midpoint p. Every common divisor of p
    and the norm at y survives. The bound p ≤ 3h keeps the new
    even input within twice y, where y = 2h. -/
theorem op_ahead_reflect (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hh : rc_count Q e o h) (hy : rc_count Q e o y) (dh : am_mul Q e o d h y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n) (dy : am_mul Q e o d y v)
    (hp : rc_count Q e o p) (yp : Smaller Q e o y p)
    (th : am_mul Q e o t h k) (pk : Within Q e o p k)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (ap : CountDvd Q e o a p) (an : CountDvd Q e o a n) :
    ∃ x b z, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o y x ∧
      Within Q e o x v ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e z ∧
      CountDvd Q e o a z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨i,hi,ni,yi⟩ := yp
  obtain ⟨x,pi⟩ := plus p i
  have hx := count_add w hp hi pi
  obtain ⟨j,hj,di⟩ := cd_mul w hd hi
  have yj := az_rotate w yi ((ri_double w two).mp di) pi
  have ih := (op_shift w yi (ad_right w law three dh am_one_left th)).mp pk
  have xv := (op_shift w yj ((ri_double w two).mp dy)).mpr (op_within_mul w hd ih di dh)
  obtain ⟨b,_,xx⟩ := cd_mul w hx hx
  obtain ⟨z,be⟩ := plus b e
  refine ⟨x,b,z,hx,cd_add w ⟨h,hh,dh⟩ ⟨i,hi,di⟩ yj,
    ⟨j,hj,aq_live w di (roc_live w (count_one w) two) ni,yj⟩,xv,xx,be,?_⟩
  obtain ⟨l,pp⟩ := plus p p
  have yx := az_rotate w yi (an_swap w pi) pp
  obtain ⟨u,_,yu⟩ := cd_mul w hy hx
  obtain ⟨r,_,yr⟩ := cd_mul w hy hj
  obtain ⟨s,_,xs⟩ := cd_mul w hx hj
  obtain ⟨m,_,lj⟩ := cd_mul w (count_add w hp hp pp) hj
  have cr := ag_distrib w yj yy yr yu
  have us := ag_distrib w yj (aq_comm w yu (cd_axis w hx)) xs xx
  have rs := ad_right w law yx yr xs lj
  have nm := bezout_translate w (az_rotate w cr rs us) (an_swap w ce) (an_swap w be)
  obtain ⟨q,hq,aq⟩ := cd_trans w (cd_add w ap ap pp) ⟨j,hj,lj⟩
  have nz := residue_add_multiple w (rc_succ (count_mul w hy hy yy) ce) ha na hq aq nm
  exact residue_dvd_transport w ha nz an

#print axioms op_ahead_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
