import AbcSliceSelect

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

variable {G H W : X}

/-- A label through the square of rad(z) passes the comparison at s=2k. -/
theorem abc_slice_light (w : rw_marked Q e o f M D P)
    (kk : IntrinsicSum Q k k s) (GG : am_mul Q e o G G H)
    (hit : AbcOutputSlice Q e o k l z a b j) (jH : Within Q e o j H) :
    AbcSliceEntry Q e o k l z G s a b j := by
  refine ⟨hit,?_⟩
  obtain ⟨hj,_,_,_,_,_,_,_,_,cz,_,_,ck,_⟩ := hit
  obtain ⟨y,_,zk,_⟩ := rpow_total w (cd_axis w cz.1) (rpow_count ck)
  have hy := abc_power_count w cz.1 zk
  obtain ⟨Y,hY,yy⟩ := cd_mul w hy hy
  obtain ⟨J,_,jY⟩ := cd_mul w hj hY
  obtain ⟨Z,HZ,_⟩ := am_total w (am_closed w GG (ad_axis w GG)) Y
  exact ⟨y,Y,J,H,Y,Z,zk,yy,jY,GG,rpow_add w zk zk kk yy,HZ,
    abc_mul_mono w hj hY jH (abc_within_self w Y) jY HZ⟩

/-- If z^k ≤ G^(2l+1) every label passes. A label
    exceeding G² would force (jT)^l E ≥ G^(2l+1) ≥ z^k. -/
theorem abc_slice_all (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (rz : AbcRadical Q e o z G) (GG : am_mul Q e o G G H)
    (zk : rpow_at Q e o z k u) (Gh : rpow_at Q e o G h v) (uv : Within Q e o u v)
    (hit : AbcOutputSlice Q e o k l z a b j) : Within Q e o j H := by
  obtain ⟨hj,nj,c,n,r,t,u',v',point,cz,jr,tl,ck,ex⟩ := hit
  have hz := cz.1
  have hG := rz.1
  have hH := count_mul w hG hG GG
  refine (abc_order w hj hH).resolve_right ?_
  rintro ⟨q,hq,_,Hq⟩
  obtain ⟨b',_,zl,_⟩ := rpow_total w (cd_axis w hz) (rpow_count tl)
  obtain ⟨⟨A,B,E,T,R,x,y,g,ra,rb,rc,Ez,AB,TE,jT,Rl,zk',xE,test⟩,_⟩ :=
    abc_output_height w point cz hj nj jr kl tl ck zl
  obtain ⟨hc,nc,_,_,_,nr,_⟩ := abc_positive w point
  have nT : ¬ SameRow Q T o := fun To => nr ((am_zero w TE).mpr (.inl To))
  have hT := count_mul w ra.1 rb.1 AB
  have hR := count_mul w hj hT jT
  have jR := divisor_within w hj (aq_live w jT nj nT) ⟨T,hT,jT⟩
  have GE := divisor_within w hG ((abc_radical_iff w hc nc).mp rc).2.1
    (abc_divisor_radical w (abc_repeat_leg_dvd w cz) rz rc)
  obtain ⟨b₀,_,Gl,_⟩ := rpow_total w (cd_axis w hG) (rpow_count tl)
  have hb := abc_power_count w hG Gl
  obtain ⟨I,hI,bb⟩ := cd_mul w hb hb
  have Hl := (rpow_product w GG Gl Gl).mpr bb
  have Ix := abc_power_mono w hH hR (within_trans w ⟨q,hq,Hq⟩ jR) Hl Rl
  have GI := (rpow_step w (rpow_add w Gl Gl ll bb) ih).mp Gh
  have vg := abc_mul_mono w hI rc.1 Ix GE (aq_comm w GI (cd_axis w hI)) xE
  obtain ⟨L,hL,uL⟩ := uv
  have yv : Within Q e o y v := ⟨L,hL,(ag_rows w (rpow_unique w zk zk') am_refl am_refl).mp uL⟩
  exact read_no_back w (test.mp ex) (within_trans w yv vg)

/-- The cut at G² contains every unit label. -/
theorem abc_slice_unit (w : rw_marked Q e o f M D P)
    (kk : IntrinsicSum Q k k s) (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (rz : AbcRadical Q e o z G) (hit : AbcOutputSlice Q e o k l z a b e) :
    AbcSliceEntry Q e o k l z G s a b e := by
  obtain ⟨H,hH,GG⟩ := cd_mul w rz.1 rz.1
  have nG := ((abc_radical_iff w hz nz).mp rz).2.1
  exact abc_slice_light w kk GG hit
    (divisor_within w (count_one w) (aq_live w GG nG nG) ⟨H,hH,am_one_left⟩)

#print axioms abc_slice_light
#print axioms abc_slice_all
#print axioms abc_slice_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
