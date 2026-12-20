import AbcMassLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b j k u d m v Y : X}

/-- Split m = u+d. The high label gives (c^k)^u ≤ Y^(ku) < j^m.
    If c^d ≤ r^m, the two factors of (c^k)^m would then give a
    strict upper bound by (j r^k)^m, contradicting the mass test. -/
theorem abc_tight_radical (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k)
    (hu : rc_count Q e o u) (hd : rc_count Q e o d)
    (ud : IntrinsicSum Q u d m) (ku : am_mul Q e o k u v)
    (hY : rc_count Q e o Y) (hit : AbcHigh Q e o m v k Y a b j) :
    ∃ c n r x y, AbcPoint Q e o a b c n r ∧ Within Q e o c Y ∧
      rpow_at Q e o r m x ∧ rpow_at Q e o c d y ∧ Smaller Q e o x y := by
  obtain ⟨⟨hj,_,c,n,r,C,R,Z,point,cY,ck,rk,jR,ZC⟩,J,V,jm,Yv,VJ⟩ := hit
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hm := count_add w hu hd ud
  obtain ⟨x,rm,hx,nx,_⟩ := abc_power w hr nr hm
  obtain ⟨y,cd,hy,ny,_⟩ := abc_power w hc nc hd
  refine ⟨c,n,r,x,y,point,cY,rm,cd,(abc_order w hy hx).resolve_left ?_⟩
  intro yx
  have hC := abc_power_count w hc ck
  have nC := abc_power_live w hc nc ck
  have hR := abc_power_count w hr rk
  obtain ⟨A,Cu,hA,_⟩ := abc_power w hC nC hu
  obtain ⟨E,Cd,hE,_⟩ := abc_power w hC nC hd
  obtain ⟨S,Rm,hS,nS,_⟩ := abc_power w hR (abc_power_live w hr nr rk) hm
  obtain ⟨p,yk,_⟩ := abc_power w hy ny hk
  obtain ⟨q,xk,_⟩ := abc_power w hx nx hk
  have yE := rpow_move w yk am_refl am_refl (abc_swap_indices w hd hk cd ck yk Cd)
  have xS := rpow_move w xk am_refl am_refl (abc_swap_indices w hm hk rm rk xk Rm)
  have ES := abc_power_mono w hy hx yx yE xS
  have AV := abc_power_mono w hc hY cY (abc_power_iterate w ck Cu ku) Yv
  have hV := abc_power_count w hY Yv
  have hJ := abc_power_count w hj jm
  obtain ⟨L,_,AE⟩ := cd_mul w hA hE
  obtain ⟨N,_,VS⟩ := cd_mul w hV hS
  obtain ⟨G,_,JS⟩ := cd_mul w hJ hS
  have LN := abc_mul_mono w hA hS AV ES AE VS
  have NG := (abc_dilate w hV hJ hS nS (aq_comm w VS (cd_axis w hS))
    (aq_comm w JS (cd_axis w hS))).mp VJ
  obtain ⟨g,hg,_,Zg⟩ := ZC
  have GL := abc_power_mono w (count_mul w hj hR jR) hC ⟨g,hg,Zg⟩
    ((rpow_product w jR jm Rm).mpr JS) (rpow_add w Cu Cd ud AE)
  exact read_no_back w NG (within_trans w GL LN)

#print axioms abc_tight_radical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
