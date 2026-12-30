import OPInsideGap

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

/-- For gaps x,y strictly below the side m, with y positive,
    x < my and x + my ≤ m². A prime m²+1 thus misses x²+y². -/
theorem op_inside_digit (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m l)
    (le : IntrinsicSum Q l e p) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (xm : Smaller Q e o x m) (ym : Smaller Q e o y m)
    (xx : am_mul Q e o x x h) (yy : am_mul Q e o y y g) (hg : IntrinsicSum Q h g u) :
    ¬ CountDvd Q e o p u := by
  intro pu
  obtain ⟨b,hb,my⟩ := cd_mul w hm hy
  obtain ⟨i,hi,ni,yi⟩ := ym
  have nm : ¬ SameRow Q m o := fun mo => ny (ro_proper w (roc_nonnegative w hy)
    (roc_nonnegative w hi) ((ag_rows w am_refl am_refl mo).mp yi)).1
  have mb := divisor_within w hm (aq_live w my nm ny) ⟨y,hy,my⟩
  have xb := (op_bound w hb hx).resolve_left fun bx => read_no_back w xm (within_trans w mb bx)
  obtain ⟨t,xt⟩ := (an_group w).reversible.toProbeSum.total x b
  obtain ⟨s,_,ms⟩ := cd_mul w hm hi
  obtain ⟨a,ha,_,xa⟩ := xm
  have xs := within_trans w (show Within Q e o x m from ⟨a,ha,xa⟩)
    (divisor_within w hm (aq_live w ms nm ni) ⟨i,hi,ms⟩)
  have tl := (op_shift w (an_swap w xt) (ag_distrib w yi my ms mm)).mpr xs
  have tp := op_limit_strict w (count_add w hx hb xt) hp.1 tl ⟨e,count_one w,am_one_live w,le⟩
  obtain ⟨z,_,bb⟩ := cd_mul w hb hb
  have hg' := count_mul w hy hy yy
  obtain ⟨n,_,pg⟩ := cd_mul w hp.1 hg'
  have zg := ad_right w (an_group w) le (aq_quad w my my mm yy bb) am_one_left pg
  exact op_inside_gap w hp hx hb xb xt tp xx bb hg zg pu ⟨g,hg',pg⟩

#print axioms op_inside_digit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
