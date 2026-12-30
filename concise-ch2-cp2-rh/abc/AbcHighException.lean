import AbcHighLift
import AbcMassPower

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

/-- The selected high label already forces a strict exception
    on this same sum. No exceptional-height bound is used. -/
theorem abc_high_exception (w : rw_marked Q e o f M D P)
    (nh : ¬ SameRow Q h o) (nv : ¬ SameRow Q v o) (hY : rc_count Q e o Y)
    (kh : am_mul Q e o k h i) (il : IntrinsicSum Q i e l)
    (hit : AbcHigh Q e o h v k Y a b j) :
    ∃ c n r x y z s, AbcPoint Q e o a b c n r ∧ Within Q e o c Y ∧
      rpow_at Q e o c i x ∧ rpow_at Q e o r l y ∧ Smaller Q e o y x ∧
      rpow_at Q e o c k z ∧ rpow_at Q e o z h s ∧ Smaller Q e o Y s := by
  obtain ⟨⟨hj,nj,c,n,r,x,y,z,point,cY,ck,rk,jy,zx⟩,J,V,jH,yv,VJ⟩ := hit
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have nY : ¬ SameRow Q Y o := by
    intro yo
    obtain ⟨g,hg,cg⟩ := cY
    exact nc (ro_proper w (roc_nonnegative w hc) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl yo).mp cg)).1
  obtain ⟨⟨g,hg,_,rg⟩,jx⟩ := abc_mass_support w point hj nj ck rk jy zx
  have yV := abc_radix_bound w nv hY nY yv
  obtain ⟨d,hd,_,Vd⟩ := VJ
  have yJ := within_trans w yV (show Within Q e o V J from ⟨d,hd,Vd⟩)
  have rJ := within_trans w (show Within Q e o r c from ⟨g,hg,rg⟩) (within_trans w cY yJ)
  obtain ⟨u,b',cu,rb,lt⟩ := abc_mass_power w point hj nj ck rk jy zx jH nh rJ kh il
  obtain ⟨s,xs,hs,_⟩ := abc_power w (abc_power_count w hc ck) (abc_power_live w hc nc ck)
    (rpow_count jH)
  have js := abc_power_strict w hj nj (abc_power_count w hc ck) (abc_power_live w hc nc ck)
    jx nh jH xs
  exact ⟨c,n,r,u,b',x,s,point,cY,cu,rb,lt,ck,xs,
    (abc_order w hs hY).resolve_left fun sy => read_no_back w js (within_trans w sy yJ)⟩

/-- Conversely a threshold at kh confines every high observation at
    exponent k to a bounded range of cutoffs Y. -/
theorem abc_tail_light (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (tail : AbcTail Q e o) :
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o z Y →
        ∀ a b j, AbcMass Q e o k Y a b j → AbcLight Q e o h v k Y a b j := by
  obtain ⟨i,hi,kh⟩ := cd_mul w hk hh
  obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨C,hC,nC,all⟩ := tail i hi (aq_live w kh nk nh)
  obtain ⟨z,cz,hz,nz,_⟩ := abc_power w hC nC hi
  refine ⟨z,hz,nz,?_⟩
  intro Y hY zY a b j hit
  obtain ⟨J,jH,hJ,_⟩ := abc_power w hit.1 hit.2.1 hh
  obtain ⟨V,_,yV,_⟩ := rpow_total w (cd_axis w hY) hv
  refine ⟨hit,J,V,jH,yV,(abc_order w hJ (abc_power_count w hY yV)).resolve_right ?_⟩
  intro VJ
  have high : AbcHigh Q e o h v k Y a b j := ⟨hit,J,V,jH,yV,VJ⟩
  obtain ⟨c,n,r,x,y,p,s,point,_,cx,ry,yx,cp,ps,ys⟩ :=
    abc_high_exception w nh nv hY kh il high
  have cC := all a b c n r l x y point il cx ry yx
  have sz := abc_power_mono w (abc_positive w point).1 hC cC (abc_power_iterate w cp ps kh) cz
  obtain ⟨g,hg,_,zg⟩ := zY
  exact read_no_back w ys (within_trans w sz ⟨g,hg,zg⟩)

#print axioms abc_high_exception
#print axioms abc_tail_light
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
