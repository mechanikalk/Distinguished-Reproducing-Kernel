import AbcCommonLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c j k n r : X}

/-- The same decomposition witnesses failure at every higher index.
    A successful comparison there would descend to the given one. -/
theorem abc_quiet_lower (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (jk : Within Q e o j k)
    (pick : AbcEarlyHeight Q e o j c) : AbcEarlyHeight Q e o k c := by
  obtain ⟨i,h,m,s,t,u,v,point,jt,cj,st,vu⟩ := (abc_common_height w).mp pick
  obtain ⟨hc,nc,_,_,hs,ns,_⟩ := abc_positive w point
  obtain ⟨x,y,z,⟨ck,⟨l,kl,sl⟩,ey⟩,hx,_,hz,_,_,_,unique⟩ :=
    abc_reading_exists w point hk (count_one w) (am_one_live w)
  rcases abc_order w hx hz with xz|zx
  · have bound : AbcEstimate Q e o c s k e := by
      intro A B C read
      obtain ⟨xA,_,zC⟩ := unique A B C read
      obtain ⟨g,hg,xg⟩ := xz
      exact ⟨g,hg,(ag_rows w xA am_refl zC).mp xg⟩
    have low := abc_fold_lower w hc nc hs ns (count_one w) (am_one_live w) jk bound
    exact (read_no_back w vu (low u v v ⟨cj,⟨t,jt,st⟩,am_one_left⟩)).elim
  have yz := am_rev (am_congr w ey am_one_left am_refl am_refl)
  exact (abc_common_height w).mpr ⟨i,h,m,s,l,x,z,point,kl,ck,
    rpow_move w sl am_refl am_refl yz,zx⟩

/-- Outside the selected heights, every decomposition already
    satisfies the height comparison with the unit coefficient. -/
theorem abc_quiet_clean (w : rw_marked Q e o f M D P)
    (clean : ¬ AbcEarlyHeight Q e o k c) (point : AbcPoint Q e o a b c n r) :
    AbcEstimate Q e o c r k e := by
  rintro x y z ⟨ck,⟨l,kl,rl⟩,ey⟩
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  have yz := am_rev (am_congr w ey am_one_left am_refl am_refl)
  have rz := rpow_move w rl am_refl am_refl yz
  refine (abc_order w (abc_power_count w hc ck) (abc_power_count w hr rz)).resolve_right ?_
  exact fun zx => clean ((abc_common_height w).mpr ⟨a,b,n,r,l,x,z,point,kl,ck,rz,zx⟩)

#print axioms abc_quiet_lower
#print axioms abc_quiet_clean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
