import BCnAverage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f m : X}

/-- The same clearing count works at every earlier endpoint.
    For the exceptional prefix through c, each inner reading costs
    at most h l, so an endpoint beyond c h absorbs all of them. -/
theorem bcn_backward_bound (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (avg : BCnAverage Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ b, rc_count Q e o b ∧ ∀ n l r, rc_count Q e o n → Within Q e o b n →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l → am_mul Q e o l n r →
      ∀ i a x, rc_count Q e o i → Within Q e o i n →
        BOTotal Q e o (BSpSlice Q e o G l) i a → am_mul Q e o m a x → Box Q e o x r := by
  obtain ⟨c,hc,late⟩ := avg m hm nm
  obtain ⟨h,hh,early⟩ := bsp_prefix_bound w data hm hc
  obtain ⟨b,hb,ch⟩ := cd_mul w hc hh
  refine ⟨b,hb,?_⟩
  intro n l r hn bn hl nl cover ln i a x hi lim mean ma
  rcases hs_row_cases w i o with io|ni
  · exact ⟨o,rc_null am_refl,⟨r,count_mul w hl hn ln,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1⟩,
      .inl ((am_zero w ma).mpr (.inr (bk_empty w io mean)))⟩
  obtain ⟨j,hj,ic|ci⟩ := rc_distance w hi hc
  · have bound : Within Q e o i c := ⟨j,hj,ic⟩
    obtain ⟨p,hp,hL⟩ := cd_mul w hh hl
    obtain ⟨t,_,ip⟩ := cd_mul w hi hp
    obtain ⟨u,_,bl⟩ := cd_mul w hb hl
    have tu := be_mono w hp bound (aq_comm w ip (cd_axis w hp))
      (aq_comm w (bhc_assoc w ch hL bl) (cd_axis w hp))
    refine be_extent w (within_trans w tu (be_mono w hl bn (aq_comm w bl (cd_axis w hl)) ln)) ?_
    refine mean (fun d y => ∀ v z, Within Q e o d c → am_mul Q e o m y v →
      am_mul Q e o d p z → Box Q e o v z) ?_ ?_ x t bound ma ip
    · intro d y do' yo v z _ my dp
      have vo := (am_zero w my).mpr (.inr yo)
      have zo := (am_zero w dp).mpr (.inl do')
      exact ⟨z,rc_null zo,bo_inside w,.inl (am_trans vo (am_rev zo))⟩
    intro d g y Y hd prev dg step v z gc mY gp
    have hg := rc_succ hd dg
    obtain ⟨_,q,read,yq⟩ := step.resolve_right (fun no => no.1 (cd_zero w hg am_refl))
    obtain ⟨s,my,_⟩ := am_total w (cd_axis w hm) y
    obtain ⟨S,mq,_⟩ := am_total w (cd_axis w hm) q
    obtain ⟨Z,_,dp⟩ := cd_mul w hd hp
    exact be_plus w (prev s Z (within_trans w ⟨e,count_one w,dg⟩ gc) my dp)
      (early g l q S hg gc hl read mq p hL) (ag_distrib w yq my mq mY)
      (ad_right w (an_group w) dg dp am_one_left gp)
  obtain ⟨v,_,li⟩ := cd_mul w hl hi
  exact be_extent w (be_mono w hl lim li ln) (late i l a x v hi ni ⟨j,hj,ci⟩ hl nl
    (fun d hd nd di => cover d hd nd (within_trans w di lim)) mean ma li)

#print axioms bcn_backward_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
