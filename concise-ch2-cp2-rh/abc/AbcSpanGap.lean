import AbcSliceLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d l p q r x y z R : X}

/-- Two powers in the interval from b to c force qb ≤ pc.
    For p + r = q, the gap from qb to qc therefore contains the full product rc. -/
theorem abc_span_gap (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (hr : rc_count Q e o r)
    (pr : IntrinsicSum Q p r q)
    (hl : rc_count Q e o l) (ld : IntrinsicSum Q l e d)
    (px : rpow_at Q e o p d x) (qy : rpow_at Q e o q d y)
    (bx : Within Q e o b x) (yc : Within Q e o y c)
    (qa : am_mul Q e o q a z) (rc : am_mul Q e o r c R) : Within Q e o R z := by
  have hc := count_add w ha hb ab
  obtain ⟨u,_,pu,_⟩ := rpow_total w (cd_axis w hp) hl
  obtain ⟨v,_,qv,_⟩ := rpow_total w (cd_axis w hq) hl
  have hv := abc_power_count w hq qv
  have uv := abc_power_mono w hp hq ⟨r,hr,pr⟩ pu qv
  obtain ⟨t,ht,pv⟩ := cd_mul w hp hv
  have xt := abc_mul_mono w hp hv (abc_within_self w p) uv ((rpow_step w pu ld).mp px) pv
  obtain ⟨j,_,prod⟩ := cd_mul w hp hq
  obtain ⟨s,_,py⟩ := cd_mul w hp (abc_power_count w hq qy)
  have qt := az_exchange w prod (aq_comm w prod (cd_axis w hq)) ((rpow_step w qv ld).mp qy) pv py
  obtain ⟨B,_,qb⟩ := cd_mul w hq hb
  obtain ⟨C,_,pc⟩ := cd_mul w hp hc
  have Bs := abc_mul_mono w hq ht (abc_within_self w q) (within_trans w bx xt) qb qt
  have sC := abc_mul_mono w hp hc (abc_within_self w p) yc py pc
  obtain ⟨g,hg,Bg⟩ := within_trans w Bs sC
  obtain ⟨H,_,qc⟩ := cd_mul w hq hc
  have group := an_group w
  have CR := ad_right w group pr pc rc qc
  have Bz := ag_distrib w (an_swap w ab) qb qa qc
  obtain ⟨h,gR⟩ := group.reversible.toProbeSum.total g R
  have hz := group.cancel (az_rotate w Bg gR CR) Bz am_refl
  exact ⟨g,hg,(ag_rows w am_refl am_refl hz).mp (an_swap w gR)⟩

#print axioms abc_span_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
