import BSgReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f j c a : X} {G : X → X → Prop}

/-- A single bound works for every clearing of the initial interval.
    Both quotients are at most the clearing, and only the finitely
    many double totals through c enter its multiplier. -/
theorem bex_initial (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hj : Whole Q e o j) (hc : rc_count Q e o c) (ha : rc_count Q e o a) :
    ∃ B, rc_count Q e o B ∧
      ∀ l i y t b x z d, rc_count Q e o l → rc_count Q e o i → ¬ SameRow Q i o →
        Within Q e o i c → rc_count Q e o y → am_mul Q e o i y l →
        BCnPart Q e o G l i t → am_mul Q e o j t b → am_mul Q e o a b x →
        IntrinsicSum Q y x z → am_mul Q e o B l d → Within Q e o z d := by
  obtain ⟨H,hH,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) hc
  obtain ⟨J,hJ,sign⟩ : ∃ J, rc_count Q e o J ∧ Box Q e o j J := by
    rcases hj with hj|⟨u,hu,uj⟩
    · exact ⟨j,hj,be_self w hj⟩
    exact ⟨u,hu,u,hu,bo_inside w,.inr uj⟩
  obtain ⟨T,hT,JH⟩ := cd_mul w hJ hH
  obtain ⟨U,hU,aT⟩ := cd_mul w ha hT
  obtain ⟨B,eU⟩ := (an_group w).reversible.toProbeSum.total e U
  refine ⟨B,count_add w (count_one w) hU eU,?_⟩
  rintro l i y t b x z d hl hi ni ic hy iy ⟨m,n,u,v,q,s,im,mn,inu,mu,hq,vq,read,qs⟩ jt ab yx Bl
  have hm := rc_succ hi im
  have hv := count_mul w hm (count_mul w hi (rc_succ hm mn) inu) mu
  have nv := aq_live w mu (roc_live w hi im) (aq_live w inu ni (roc_live w hm mn))
  have yl := be_mono w hy (be_pos w hi ni) (am_one_right w (cd_axis w hy))
    (aq_comm w iy (cd_axis w hy))
  have ql := be_mono w hq (be_pos w hv nv) (am_one_right w (cd_axis w hq))
    (aq_comm w vq (cd_axis w hq))
  obtain ⟨L,_,Hl⟩ := cd_mul w hH hl
  obtain ⟨L',_,Tl⟩ := cd_mul w hT hl
  obtain ⟨N,_,Ul⟩ := cd_mul w hU hl
  have tL := bq_box_mul w (show Box Q e o q l from ⟨q,hq,ql,.inl am_refl⟩)
    (early i s hi ni ic read) qs (aq_comm w Hl (cd_axis w hl))
  have bL' := bq_box_mul w sign tL jt (bhc_assoc w JH Hl Tl)
  have xN := bq_box_mul w (be_self w ha) bL' ab (bhc_assoc w aT Tl Ul)
  exact bds_harmonic_add w yl (bk_upper w xN) yx (ad_right w (an_group w) eU am_one_left Ul Bl)

#print axioms bex_initial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
