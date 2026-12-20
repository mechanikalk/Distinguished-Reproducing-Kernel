import AbcBucketIndices
import AbcTightRadical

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

variable {Y : X}

/-- Compare the radical with the height of the sum itself. Both
    classes include every positive label passing the original mass test. -/
def AbcLargeRadical (Q : X → X → Prop) (e o m d k Y a b j : X) : Prop :=
  AbcMass Q e o k Y a b j ∧
    ∃ c n r x y, AbcPoint Q e o a b c n r ∧
      rpow_at Q e o r m x ∧ rpow_at Q e o c d y ∧ Within Q e o y x

def AbcSmallRadical (Q : X → X → Prop) (e o m d k Y a b j : X) : Prop :=
  AbcMass Q e o k Y a b j ∧
    ∃ c n r x y, AbcPoint Q e o a b c n r ∧
      rpow_at Q e o r m x ∧ rpow_at Q e o c d y ∧ Smaller Q e o x y

theorem abc_radical_split (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hd : rc_count Q e o d)
    (hit : AbcMass Q e o k Y a b j) :
    AbcLargeRadical Q e o m d k Y a b j ∨ AbcSmallRadical Q e o m d k Y a b j := by
  obtain ⟨c,n,r,_,_,_,point,_⟩ := hit.2.2
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨x,rm,hx,_⟩ := abc_power w hr nr hm
  obtain ⟨y,cd,hy,_⟩ := abc_power w hc nc hd
  rcases abc_order w hy hx with yx|xy
  · exact .inl ⟨hit,c,n,r,x,y,point,rm,cd,yx⟩
  exact .inr ⟨hit,c,n,r,x,y,point,rm,cd,xy⟩

/-- Different witnesses for the product and radical cannot change sides. -/
theorem abc_radical_separate (w : rw_marked Q e o f M D P)
    (big : AbcLargeRadical Q e o m d k Y a b j)
    (small : AbcSmallRadical Q e o m d k Y a b j) : False := by
  obtain ⟨_,c,n,r,x,y,p,rm,cd,g,hg,yg⟩ := big
  obtain ⟨_,C,N,R,U,V,q,Rm,Cd,uv⟩ := small
  obtain ⟨cC,_,rR⟩ := abc_point_unique w p q am_refl am_refl
  exact read_no_back w uv ⟨g,hg,(ag_rows w (rpow_congr w cd Cd cC am_refl)
    am_refl (rpow_congr w rm Rm rR am_refl)).mp yg⟩

theorem abc_high_small (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hu : rc_count Q e o u) (hd : rc_count Q e o d)
    (indices : AbcBucketIndices Q e o k u m v d)
    (hY : rc_count Q e o Y) (hit : AbcHigh Q e o m v k Y a b j) :
    AbcSmallRadical Q e o m d k Y a b j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ku,ud,_⟩ := indices
  obtain ⟨c,n,r,x,y,point,_,rm,cd,xy⟩ := abc_tight_radical w hk hu hd ud ku hY hit
  exact ⟨hit.1,c,n,r,x,y,point,rm,cd,xy⟩

/-- No label cutoff is needed on sums with c^d ≤ r^m. -/
theorem abc_large_light (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hu : rc_count Q e o u) (hd : rc_count Q e o d)
    (hm : rc_count Q e o m) (hv : rc_count Q e o v)
    (indices : AbcBucketIndices Q e o k u m v d)
    (hY : rc_count Q e o Y) (hit : AbcLargeRadical Q e o m d k Y a b j) :
    AbcLight Q e o m v k Y a b j := by
  obtain ⟨J,jm,hJ,_⟩ := abc_power w hit.1.1 hit.1.2.1 hm
  obtain ⟨V,_,Yv,_⟩ := rpow_total w (cd_axis w hY) hv
  exact ⟨hit.1,J,V,jm,Yv,(abc_order w hJ (abc_power_count w hY Yv)).resolve_right
    fun vj => abc_radical_separate w hit
      (abc_high_small w hk hu hd indices hY ⟨hit.1,J,V,jm,Yv,vj⟩)⟩

#print axioms AbcLargeRadical
#print axioms AbcSmallRadical
#print axioms abc_radical_split
#print axioms abc_radical_separate
#print axioms abc_high_small
#print axioms abc_large_light
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
