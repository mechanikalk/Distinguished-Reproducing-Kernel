import AbcParcelLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c g j k l t x y z : X}

/-- Compare the label at k with a bound at its successor. Multiplying
    the strict lower comparison by the width gives Y^(k+1) < W z^k.
    After one more factor z, the upper comparison bounds z by (WH)Y.
    Substitution in the first comparison leaves Y < (WH)^(k+1). -/
theorem abc_lift_cross (w : rw_marked Q e o f M D P) {Y W H L U V : X}
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (hj : rc_count Q e o j) (kl : IntrinsicSum Q k e l) (lL : IntrinsicSum Q l e L)
    (Wj : am_mul Q e o W j g) (Yg : Within Q e o Y g)
    (Yk : rpow_at Q e o Y k y) (zk : rpow_at Q e o z k x)
    (jy : am_mul Q e o j y t) (tx : Smaller Q e o t x)
    (zl : rpow_at Q e o z l a) (YL : rpow_at Q e o Y L b)
    (Hb : am_mul Q e o H b c) (ac : Within Q e o a c)
    (WH : am_mul Q e o W H U) (Ul : rpow_at Q e o U l V) :
    Smaller Q e o Y V := by
  have hx := abc_power_count w hz zk
  have hy := abc_power_count w hY Yk
  have ht := count_mul w hj hy jy
  have hU := count_mul w hW hH WH
  have hV := abc_power_count w hU Ul
  obtain ⟨S,Yl,hS,_⟩ := abc_power w hY nY (rpow_count zl)
  have Yy := (rpow_step w Yk kl).mp Yl
  obtain ⟨T,_,Wt⟩ := cd_mul w hW ht
  obtain ⟨N,hN,Wx⟩ := cd_mul w hW hx
  have ST := abc_mul_mono w hY hy Yg (abc_within_self w y) Yy (am_compose w Wj jy Wt)
  have SN := abc_smooth_above w hS hN ST ((abc_dilate w ht hx hW nW Wt Wx).mp tx)
  obtain ⟨R,hR,UY⟩ := cd_mul w hU hY
  have zR : Within Q e o z R := by
    refine (abc_order w hz hR).resolve_right ?_
    rintro ⟨i,hi,_,Ri⟩
    have hc := count_mul w hH (abc_power_count w hY YL) Hb
    obtain ⟨A,_,Wa⟩ := cd_mul w hW (abc_power_count w hz zl)
    obtain ⟨C,_,Wc⟩ := cd_mul w hW hc
    obtain ⟨G,_,zS⟩ := cd_mul w hz hS
    have zN := raq_cross w Wx ((rpow_step w zk kl).mp zl) Wa
    have YS := (rpow_step w Yl lL).mp YL
    have RS := am_compose w UY YS (am_compose w WH Hb Wc)
    have AC := abc_mul_mono w hW hc (abc_within_self w W) ac Wa Wc
    have CG := abc_mul_mono w hR hS ⟨i,hi,Ri⟩ (abc_within_self w S) RS zS
    exact read_no_back w ((abc_dilate w hS hN hz nz zS zN).mp SN) (within_trans w AC CG)
  obtain ⟨K,_,Uk,_⟩ := rpow_total w (cd_axis w hU) (rpow_count Yk)
  obtain ⟨B,hB,Ky⟩ := cd_mul w (abc_power_count w hU Uk) hy
  have xB := abc_power_mono w hz hR zR zk ((rpow_product w UY Uk Yk).mpr Ky)
  have WU := divisor_within w hW (aq_live w WH nW nH) ⟨H,hH,WH⟩
  obtain ⟨D',_,UB⟩ := cd_mul w hU hB
  have Vy := am_compose w ((rpow_step w Uk kl).mp Ul) Ky UB
  have ND := abc_mul_mono w hW hB WU xB Wx UB
  refine (abc_order w hV hY).resolve_left ?_
  intro VY
  have DS := abc_mul_mono w hV hy VY (abc_within_self w y) Vy Yy
  exact read_no_back w SN (within_trans w ND DS)

#print axioms abc_lift_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
