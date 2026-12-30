import OPLogSide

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


/-- Take n = R·2^(AR) and k = 2n². Both the step F and the scale R
    divide the endpoint Fk. Since R ≤ 2^R the whole endpoint fits
    in 2^(CR) with C = 2F + 2(A+1), fixed before choosing R. -/
theorem op_log_scan {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (eight : am_mul Q e o l d i) (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o) :
    ∃ C, rc_count Q e o C ∧ ∀ R, rc_count Q e o R → (¬ SameRow Q R o) →
    ∃ L k u m Z n b, rc_count Q e o L ∧ (¬ SameRow Q L o) ∧
      am_mul Q e o R L u ∧ am_mul Q e o F k u ∧ am_mul Q e o C R m ∧
      rpow_at Q e o d m Z ∧ Within Q e o u Z ∧ rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
      am_mul Q e o n n b ∧ am_mul Q e o d b k ∧ OPLogSide Q e o d t l i F R n := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have big : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨A,hA,side⟩ := op_log_side w two three four eight hF
  obtain ⟨X',hX,fd⟩ := cd_mul w hF hd
  obtain ⟨B,ea⟩ := plus e A
  obtain ⟨Y,bb⟩ := plus B B
  obtain ⟨C,xy⟩ := plus X' Y
  have hB := count_add w one hA ea
  have hY := count_add w hB hB bb
  have hC := count_add w hX hY xy
  refine ⟨C,hC,?_⟩
  intro R hR nR
  obtain ⟨s,hs,ar⟩ := cd_mul w hA hR
  obtain ⟨y,_,dy,_⟩ := rpow_total w (cd_axis w hd) hs
  have hy := op_period_power_count w hd dy
  have ny := op_pow_live w nd dy
  obtain ⟨n,hn,ry⟩ := cd_mul w hR hy
  obtain ⟨b,hb,sq⟩ := cd_mul w hn hn
  obtain ⟨k,hk,db⟩ := cd_mul w hd hb
  obtain ⟨u,_,fk⟩ := cd_mul w hF hk
  have xb := am_compose w fd db fk
  obtain ⟨z,hz,yn⟩ := cd_mul w hy hn
  obtain ⟨L,hL,xz⟩ := cd_mul w hX hz
  have nn := aq_live w ry nR ny
  have nL := aq_live w xz (aq_live w fd nF nd) (aq_live w yn ny nn)
  have rz := op_reassociate w ry yn sq
  have rl := op_reassociate w rz (aq_comm w xz (cd_axis w hz))
    (aq_comm w xb (cd_axis w hb))
  obtain ⟨x,hx,xr⟩ := cd_mul w hX hR
  obtain ⟨j,_,br⟩ := cd_mul w hB hR
  obtain ⟨p,_,yr⟩ := cd_mul w hY hR
  obtain ⟨m,_,cr⟩ := cd_mul w hC hR
  obtain ⟨v,_,dx,_⟩ := rpow_total w (cd_axis w hd) hx
  obtain ⟨r,_,dr,_⟩ := rpow_total w (cd_axis w hd) hR
  have hv := op_period_power_count w hd dx
  obtain ⟨q,hq,rq⟩ := cd_mul w (op_period_power_count w hd dr) hy
  obtain ⟨a,ha,qq⟩ := cd_mul w hq hq
  obtain ⟨Z,_,vz⟩ := cd_mul w hv ha
  have dj := rpow_add w dr dy (ad_right w (an_group w) ea am_one_left ar br) rq
  have dp := rpow_add w dj dj (ad_right w (an_group w) bb br br yr) qq
  have dm := rpow_add w dx dp (ad_right w (an_group w) xy xr yr cr) vz
  have nq := op_target_bound w hy (op_pow_covers w hd big dr) ry rq
    (show Within Q e o q q from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩)
  have xv := within_trans w (divisor_within w hX (aq_live w xr (aq_live w fd nF nd) nR)
    ⟨R,hR,xr⟩) (op_pow_covers w hd big dx)
  exact ⟨L,k,u,m,Z,n,b,hL,nL,rl,fk,cr,dm,
    op_mul_limits w hv hb xv (op_double_band_square w hn hq nq sq qq) xb vz,
    hn,nn,sq,db,side R s y n hR nR ar dy ry⟩

#print axioms op_log_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
