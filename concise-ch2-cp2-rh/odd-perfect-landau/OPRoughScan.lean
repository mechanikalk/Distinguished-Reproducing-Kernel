import OPFocusReturn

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


/-- Choose the coefficient before the stride. A unit-stride scan
    at scale RF has the same side condition as the F-stride scan
    at R. The extra copy of RF in the exponent covers the stride. -/
theorem op_rough_scan (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (eight : am_mul Q e o l d i) :
    ∃ C, rc_count Q e o C ∧ (¬ SameRow Q C o) ∧
    ∀ F R S, rc_count Q e o F → (¬ SameRow Q F o) →
      rc_count Q e o R → (¬ SameRow Q R o) → am_mul Q e o R F S →
    ∃ L k u m Z n b, rc_count Q e o L ∧ (¬ SameRow Q L o) ∧
      am_mul Q e o R L u ∧ am_mul Q e o F k u ∧ am_mul Q e o C S m ∧
      rpow_at Q e o d m Z ∧ Within Q e o u Z ∧ rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
      am_mul Q e o n n b ∧ am_mul Q e o d b k ∧ OPLogSide Q e o d t l i F R n := by
  have one := count_one w
  have hd := rc_succ one two
  obtain ⟨A,hA,scan⟩ := op_log_scan w two three four eight one (am_one_live w)
  obtain ⟨C,ae⟩ := (an_group w).reversible.toProbeSum.total A e
  have hC := rc_succ hA ae
  refine ⟨C,hC,roc_live w hA ae,?_⟩
  intro F R S hF nF hR nR rf
  have hS := count_mul w hR hF rf
  have nS := aq_live w rf nR nF
  obtain ⟨B,k,u',x,y,n,b,hB,nB,sb,ek,ax,dy,uy,hn,nn,sq,db,side⟩ := scan S hS nS
  obtain ⟨g,a,v,r,Y,G,H,z,hg,grid,se,mi,lv,dY,yt,gt,gh,an,zn⟩ := side
  have sk := am_move w sb am_refl am_refl (am_congr w ek am_one_left am_refl am_refl)
  have hk := count_mul w hS hB sk
  obtain ⟨u,_,fk⟩ := cd_mul w hF hk
  obtain ⟨T,hT,fb⟩ := cd_mul w hF hB
  obtain ⟨L,hL,ft⟩ := cd_mul w hF hT
  have ts := am_compose w fb (aq_comm w sk (cd_axis w hB)) fk
  have rl := op_reassociate w rf ft (aq_comm w ts (cd_axis w hS))
  obtain ⟨m,_,cs⟩ := cd_mul w hC hS
  obtain ⟨p,_,ds,_⟩ := rpow_total w (cd_axis w hd) hS
  have hp := op_period_power_count w hd ds
  obtain ⟨Z,_,py⟩ := cd_mul w hp (op_period_power_count w hd dy)
  have dm := rpow_add w ds dy (ad_right w (an_group w) (an_swap w ae) am_one_left ax cs) py
  have ky := within_trans w (show Within Q e o k u' from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w am_one_left ek am_refl am_refl)⟩) uy
  have fp := within_trans w (divisor_within w hF nS ⟨R,hR,aq_comm w rf (cd_axis w hF)⟩)
    (op_pow_covers w hd ⟨e,one,am_one_live w,two⟩ ds)
  have link := am_move w rf am_refl am_refl
    (am_congr w (am_one_right w (cd_axis w hS)) se am_refl am_refl)
  exact ⟨L,k,u,m,Z,n,b,hL,aq_live w ft nF (aq_live w fb nF nB),rl,fk,cs,dm,
    op_mul_limits w hp hk fp ky fk py,hn,nn,sq,db,g,a,v,r,Y,G,H,z,hg,grid,link,mi,lv,
    dY,yt,gt,gh,an,zn⟩

#print axioms op_rough_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
