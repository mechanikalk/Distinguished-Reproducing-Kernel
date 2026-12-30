import BMoReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f n l : X}

/-- The same clearing count works for the mean and the mass. -/
theorem brv_mean_cover (w : rw_marked Q e o f M D P) (cover : BCnCovers Q e o n l) :
    BACovers Q e o n l := by
  intro d hd nd dn
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,db⟩ := plus d e
  obtain ⟨c,bc⟩ := plus b e
  have hb := rc_succ hd db
  have hc := rc_succ hb bc
  obtain ⟨u,hu,dc⟩ := cd_mul w hd hc
  obtain ⟨v,_,bu⟩ := cd_mul w hb hu
  exact cd_trans w ⟨c,hc,dc⟩ (cd_trans w ⟨b,hb,aq_comm w bu (cd_axis w hu)⟩
    (cover d b c u v hd nd dn db bc dc bu))

/-- Write b = n+1, c = n+2. In the identity 2cb S + l M = c A,
    the last two terms are each bounded by lcb at the requested
    magnification. Subtract, then cancel the positive count 2cb. -/
theorem brv_mean_zero (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (avg : BCnAverage Q e o G) (thin : BOThin Q e o G) : BCnZero Q e o G := by
  intro m hm nm
  obtain ⟨B,hB,small⟩ := avg m hm nm
  obtain ⟨C,hC,bound⟩ := thin m hm nm
  obtain ⟨D',hD,after⟩ := bb_middle_after w hB hC
  refine ⟨D',hD,?_⟩
  intro n l s S hn nz dn hl nl cover mass ms
  obtain ⟨Bn,Cn,_⟩ := after n dn
  have over := brv_mean_cover w cover
  obtain ⟨a,mean⟩ := bcn_average_read w data hn over
  obtain ⟨x,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,nb⟩ := plus n e
  obtain ⟨c,bc⟩ := plus b e
  have hb := rc_succ hn nb
  have hc := rc_succ hb bc
  obtain ⟨t,ss⟩ := plus s s
  obtain ⟨u,bt,_⟩ := am_total w (cd_axis w hb) t
  obtain ⟨v,ca,_⟩ := am_total w (cd_axis w hc) a
  obtain ⟨y,cu,_⟩ := am_total w (cd_axis w hc) u
  obtain ⟨z,lx,_⟩ := am_total w (cd_axis w hl) x
  have yz := bcn_mean w data hn nz hl mass mean total nb bc ss bt ca cu lx
  obtain ⟨p,hp,cb⟩ := cd_mul w hc hb
  obtain ⟨i,two⟩ := plus e e
  obtain ⟨q,hq,ip⟩ := cd_mul w (rc_succ (count_one w) two) hp
  have np := aq_live w cb (roc_live w hb bc) (roc_live w hn nb)
  have nq := aq_live w ip (ri_two_live w two) np
  have pt := am_compose w cb bt cu
  have qs := am_compose w (aq_comm w ip (cd_axis w hp)) ((ri_double w two).mpr ss) pt
  obtain ⟨r,_,ln⟩ := cd_mul w hl hn
  obtain ⟨j,_,lb⟩ := cd_mul w hl hb
  obtain ⟨k,_,lp⟩ := cd_mul w hl hp
  obtain ⟨h,_,lq⟩ := cd_mul w hl hq
  obtain ⟨N,_,nn⟩ := cd_mul w hn hn
  have before : Within Q e o n b := ⟨e,count_one w,nb⟩
  have nc := within_trans w before ⟨e,count_one w,bc⟩
  have rm := cd_axis w hm
  obtain ⟨A,ma,_⟩ := am_total w rm a
  obtain ⟨X',mx,_⟩ := am_total w rm x
  obtain ⟨Y,my,_⟩ := am_total w rm y
  obtain ⟨Z,mz,_⟩ := am_total w rm z
  obtain ⟨V,mv,_⟩ := am_total w rm v
  have left := bq_box_mul w (be_self w hc)
    (be_extent w (be_mono w hl before ln lb) (small n l a A r hn nz Bn hl nl over mean ma ln))
    (packet_commute w ma ca mv) (packet_commute w lb cb lp)
  have right := bq_box_mul w (be_self w hl)
    (be_extent w (bmo_mul w hn hb nc before nn cb) (bound n x X' N hn nz Cn total mx nn))
    (packet_commute w mx lx mz) lp
  have diff := bq_box_diff w left right (ag_distrib w yz my mz mv)
    (ag_distrib w ((ri_double w two).mp ip) lp lp lq)
  exact be_drop w hq nq hl (whole_mul w (.inl hm) (bcn_whole w data mass) ms)
    (packet_commute w ms qs my) (aq_comm w lq (cd_axis w hq)) diff

/-- The mean test is exactly the joint test on this row's double
    totals and their signed reciprocal mass. -/
theorem brv_mean (w : rw_marked Q e o f M D P) (data : BOData Q e o G) :
    BCnAverage Q e o G ↔ BOThin Q e o G ∧ BCnZero Q e o G := by
  constructor
  · intro avg
    have thin := bcn_backward w data avg
    exact ⟨thin,brv_mean_zero w data avg thin⟩
  exact fun both => bcn_forward w data both.1 both.2

#print axioms brv_mean_cover
#print axioms brv_mean_zero
#print axioms brv_mean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
