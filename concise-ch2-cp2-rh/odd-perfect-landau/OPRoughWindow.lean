import OPRoughPrice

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


/-- The bound and the number of repeated marks are independent.
    Set B = b+1, Y = 2^(4B). With one coefficient C we can choose
    T marks below the common input limit 2^(C Y² T), all reading
    the same squarefree q with no nonunit divisor through B. -/
theorem op_rough_window (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) :
    ∃ C, rc_count Q e o C ∧ (¬ SameRow Q C o) ∧
    ∀ b, rc_count Q e o b → ∃ B i Y U, IntrinsicSum Q b e B ∧ am_mul Q e o l B i ∧
      rpow_at Q e o d i Y ∧ am_mul Q e o Y Y U ∧ Smaller Q e o b Y ∧
    ∀ T, rc_count Q e o T → (¬ SameRow Q T o) →
    ∃ V W Z R q S z, am_mul Q e o U T V ∧ am_mul Q e o C V W ∧ rpow_at Q e o d W Z ∧
      rc_count Q e o R ∧ Within Q e o T R ∧ rc_count Q e o q ∧ (¬ SameRow Q q o) ∧
      OPClean Q e o q ∧
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y B → SameRow Q y e) ∧
      OPRowProduct Q e o S T z ∧ ∀ p, S p → OPLogMark Q e o d b R Z o Z p q := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  obtain ⟨s,hs,six⟩ := cd_mul w ht hd
  obtain ⟨u',hu',eighteen⟩ := cd_mul w hs ht
  obtain ⟨i,hi,eight⟩ := cd_mul w hl hd
  obtain ⟨j,hj,scale⟩ := cd_mul w hi hu'
  obtain ⟨J,hJ,double⟩ := cd_mul w hj hd
  have nj := aq_live w scale (aq_live w eight nl nd)
    (aq_live w eighteen (aq_live w six (roc_live w hd three) nd) (roc_live w hd three))
  have nJ := aq_live w double nj nd
  obtain ⟨m,hm,jm⟩ := cd_mul w hJ hd
  have nm := aq_live w jm nJ nd
  obtain ⟨v,hv,fj⟩ := cd_mul w hl hJ
  obtain ⟨z,hz,lz⟩ := cd_mul w hl hv
  obtain ⟨_,_,dz,_⟩ := rpow_total w (cd_axis w hd) hz
  obtain ⟨g₀,hg₀,ng₀,_,first⟩ := op_short_cover w two three four hv (aq_live w fj nl nJ) lz dz
  obtain ⟨a,ha,da⟩ := cd_mul w hd hg₀
  obtain ⟨H,hH,am⟩ := cd_mul w ha hm
  obtain ⟨u,hu,ha'⟩ := cd_mul w hH ha
  obtain ⟨D',hD,nD,scan⟩ := op_rough_scan w two three four eight
  obtain ⟨C,hC,du⟩ := cd_mul w hD hu
  have na := aq_live w da nd ng₀
  refine ⟨C,hC,aq_live w du nD (aq_live w ha' (aq_live w am na nm) na),?_⟩
  intro b hb
  obtain ⟨B,be⟩ := (an_group w).reversible.toProbeSum.total b e
  have hB := rc_succ hb be
  have nB := roc_live w hb be
  obtain ⟨E,hE,le⟩ := cd_mul w hl hB
  obtain ⟨Y,_,dy,_⟩ := rpow_total w (cd_axis w hd) hE
  have hY := op_period_power_count w hd dy
  obtain ⟨U,hU,yy⟩ := cd_mul w hY hY
  have BY := within_trans w (divisor_within w hB (aq_live w le nl nB)
    ⟨l,hl,aq_comm w le (cd_axis w hB)⟩) (op_pow_covers w hd ⟨e,one,am_one_live w,two⟩ dy)
  have by' := (op_bound w hY hb).resolve_left fun yb =>
    read_no_back w ⟨e,one,am_one_live w,be⟩ (within_trans w BY yb)
  refine ⟨B,E,Y,U,be,le,dy,yy,by',?_⟩
  obtain ⟨c,hc,nc,cy,last⟩ := op_short_cover w two three four hB nB le dy
  obtain ⟨g,hg,gc⟩ := cd_mul w hg₀ hc
  have ng := aq_live w gc ng₀ nc
  obtain ⟨F,hF,ac⟩ := cd_mul w ha hc
  have dg := op_reassociate w da gc ac
  have nF := aq_live w ac na nc
  have gf : CountDvd Q e o g F := ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩
  have cover := fun r hr nr rv => cd_trans w (first r hr nr rv)
    (cd_trans w (show CountDvd Q e o g₀ g from ⟨c,hc,gc⟩) gf)
  have skipSmall := fun r hr nr rb => cd_trans w (last r hr nr rb)
    (show CountDvd Q e o c F from ⟨a,ha,aq_comm w ac (cd_axis w hc)⟩)
  obtain ⟨h,hh,fm⟩ := cd_mul w hF hm
  intro T hT nT
  obtain ⟨R,hR,wt⟩ := cd_mul w hh hT
  have nR := aq_live w wt (aq_live w fm nF nm) nT
  have tr := divisor_within w hT nR ⟨h,hh,aq_comm w wt (cd_axis w hT)⟩
  obtain ⟨S,_,rf⟩ := cd_mul w hR hF
  obtain ⟨L,k,x,y,Z',n,r,hL,nL,rl,fk,ds,dz',xz,hn,nn,sq,db,side⟩ := scan F R S hF nF hR nR rf
  obtain ⟨V,hV,ut⟩ := cd_mul w hU hT
  obtain ⟨W,hW,cv⟩ := cd_mul w hC hV
  obtain ⟨Z,_,pw,_⟩ := rpow_total w (cd_axis w hd) hW
  have yw := op_rough_price w hD ha hm am ha' du hc hY cy ac fm wt rf ds hT yy ut cv
  have xZ := within_trans w xz (op_delete_pad w hd nd dz' yw pw)
  obtain ⟨q,A,z',band,clean,small,rows,each⟩ := op_rough_block w two three four six eighteen
    eight scale double hJ nJ fj cover hb be skipSmall hg ng dg hm nm jm fm wt hT nT hL nL rl fk xZ
    hn nn sq db side
  exact ⟨V,W,Z,R,q,A,z',ut,cv,pw,hR,tr,band.1,band.2.1,clean,small,rows,each⟩

#print axioms op_rough_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
