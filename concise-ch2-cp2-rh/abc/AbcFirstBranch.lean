import AbcColumnContrast

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d j k l n r : X}

/-- Keep the decomposition witnessing the failed unit estimate,
    with a first summand divisible by the designated count. -/
def AbcFirstPoint (Q : X → X → Prop) (e o d k a b c : X) : Prop :=
  CountDvd Q e o d a ∧ ∃ n r, AbcPoint Q e o a b c n r ∧ ¬ AbcEstimate Q e o c r k e

/-- A single reading suffices since all its representatives agree. -/
theorem abc_first_pick (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hit : AbcFirstPoint Q e o d k a b c) :
    AbcEarlyHeight Q e o k c := by
  obtain ⟨_,n,r,point,miss⟩ := hit
  obtain ⟨x,y,z,⟨ck,⟨m,km,rm⟩,ey⟩,hx,_,hz,_,_,_,unique⟩ :=
    abc_reading_exists w point hk (count_one w) (am_one_live w)
  rcases abc_order w hx hz with ⟨h,hh,xh⟩|zx
  · refine (miss ?_).elim
    intro u v t read
    obtain ⟨xu,_,zt⟩ := unique u v t read
    exact ⟨h,hh,(ag_rows w xu am_refl zt).mp xh⟩
  have yz := am_rev (am_congr w ey am_one_left am_refl am_refl)
  exact (abc_common_height w).mpr
    ⟨a,b,n,r,m,x,z,point,km,ck,rpow_move w rm am_refl am_refl yz,zx⟩

/-- The outer square keeps a and c as factors of its first summand.
    An estimate there would descend first to a+c and then to c. -/
theorem abc_first_outer (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (kl : IntrinsicSum Q k e l) (lk : IntrinsicSum Q l k j)
    (point : AbcPoint Q e o a b c n r) (odd : ¬ CountDvd Q e o d b)
    (miss : ¬ AbcEstimate Q e o c r k e) :
    ∃ A B Z u r s, IntrinsicSum Q a c u ∧ am_mul Q e o u u Z ∧ CountDvd Q e o c A ∧
      CountDvd Q e o a A ∧ am_mul Q e o a c r ∧ am_mul Q e o d r s ∧
      am_mul Q e o d s A ∧ am_mul Q e o b b B ∧ AbcFirstPoint Q e o d j A B Z := by
  obtain ⟨u,A,B,Z,m,s,R,v,h,plus,ac,dv,dh,bb,uu,out,ru,sR,even,_⟩ :=
    abc_fold_outer w point two odd
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨_,_,_,_,hs,_⟩ := abc_positive w out
  have hd := rc_succ (count_one w) two
  have hv := count_mul w point.1 hc ac
  have vh : CountDvd Q e o v h := ⟨d,hd,aq_comm w dv (cd_axis w hv)⟩
  have vA := cd_trans w vh ⟨d,hd,aq_comm w dh (cd_axis w (count_mul w hd hv dv))⟩
  have cv : CountDvd Q e o c v := ⟨a,point.1,aq_comm w ac (cd_axis w hc)⟩
  have av : CountDvd Q e o a v := ⟨c,hc,ac⟩
  refine ⟨A,B,Z,u,v,h,plus,uu,cd_trans w cv vA,cd_trans w av vA,ac,dv,dh,bb,even,m,s,out,?_⟩
  intro bound
  have hu := count_add w point.1 hc plus
  have nu := abc_add_live w point.1 hc point.2.2.1 plus
  have lower := abc_square_descent w hu nu hr nr (count_one w) (am_one_live w)
    hs uu ru sR kl lk bound
  exact miss (abc_estimate_lower w hc hu ⟨a,point.1,an_swap w plus⟩ lower)

/-- One square takes the old height as its root, the other takes
    the sum of that height and the even summand. Both retain an
    even first summand for the next step. -/
theorem abc_first_branch (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (kl : IntrinsicSum Q k e l) (lk : IntrinsicSum Q l k j)
    (hit : AbcFirstPoint Q e o d k a b c) :
    (∃ A B Z r s, am_mul Q e o c c Z ∧ am_mul Q e o a b r ∧ am_mul Q e o d r s ∧
      am_mul Q e o d s A ∧ AbcFirstPoint Q e o d j A B Z) ∧
    ∃ A B Z u r s, IntrinsicSum Q a c u ∧ am_mul Q e o u u Z ∧ CountDvd Q e o c A ∧
      CountDvd Q e o a A ∧ am_mul Q e o a c r ∧ am_mul Q e o d r s ∧
      am_mul Q e o d s A ∧ am_mul Q e o b b B ∧ AbcFirstPoint Q e o d j A B Z := by
  obtain ⟨even,n,r,point,miss⟩ := hit
  have odd := (abc_one_odd w point two).resolve_right (fun no => no even)
  refine ⟨?_,abc_first_outer w two kl lk point odd miss⟩
  obtain ⟨A,B,Z,m,s,_,u,v,_,ab,du,dv,_,_,cc,out,rc,sR,dA,_⟩ :=
    abc_fold_inner w point two even
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨_,_,_,_,hs,_⟩ := abc_positive w out
  exact ⟨A,B,Z,u,v,cc,ab,du,dv,dA,m,s,out,fun bound => miss
    (abc_square_descent w hc nc hr nr (count_one w) (am_one_live w) hs cc rc sR kl lk bound)⟩

/-- Put an odd summand second before taking the outer square.
    This starts the two branches from any selected height. -/
theorem abc_first_start (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (kl : IntrinsicSum Q k e l) (lk : IntrinsicSum Q l k j)
    (hit : AbcEarlyHeight Q e o k c) :
    ∃ A B Z, Within Q e o c Z ∧ AbcFirstPoint Q e o d j A B Z := by
  obtain ⟨a,b,n,r,m,x,y,point,km,ck,rm,yx⟩ := (abc_common_height w).mp hit
  have miss : ¬ AbcEstimate Q e o c r k e :=
    fun bound => read_no_back w yx (bound x y y ⟨ck,⟨m,km,rm⟩,am_one_left⟩)
  have ordered : ∃ i h, AbcPoint Q e o i h c n r ∧ ¬ CountDvd Q e o d h := by
    rcases abc_one_odd w point two with ob|oa
    · exact ⟨a,b,point,ob⟩
    exact ⟨b,a,abc_point_swap w point,oa⟩
  obtain ⟨i,h,start,odd⟩ := ordered
  obtain ⟨A,B,Z,u,_,_,plus,uu,_,_,_,_,_,_,next⟩ := abc_first_outer w two kl lk start odd miss
  have hu := count_add w start.1 (abc_positive w start).1 plus
  have cu : Within Q e o c u := ⟨i,start.1,an_swap w plus⟩
  exact ⟨A,B,Z,within_trans w cu (count_square_bound w hu uu),next⟩

#print axioms AbcFirstPoint
#print axioms abc_first_pick
#print axioms abc_first_outer
#print axioms abc_first_branch
#print axioms abc_first_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
