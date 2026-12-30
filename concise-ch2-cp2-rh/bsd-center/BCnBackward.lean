import BCnBackwardBound
import BCnBackwardRun

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f : X}

/-- Control the last mean and twice its accumulated predecessors at
    magnification 3 k. The common multiple then cancels on both sides. -/
theorem bcn_backward (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (avg : BCnAverage Q e o G) : BOThin Q e o G := by
  intro k hk nk
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨i,two⟩ := plus e e
  obtain ⟨j,three⟩ := plus i e
  have hi := rc_succ (count_one w) two
  have hj := rc_succ hi three
  have nj := roc_live w hi three
  obtain ⟨m,hm,jk⟩ := cd_mul w hj hk
  obtain ⟨b,hb,bound⟩ := bcn_backward_bound w data avg hm (aq_live w jk nj nk)
  refine ⟨b,hb,?_⟩
  intro n u y s hn _ bn total ku nn
  have hs := count_mul w hn hn nn
  have hu := bo_signed w (bo_sum_data w data) total
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hn
  obtain ⟨r,_,ln⟩ := cd_mul w hl hn
  obtain ⟨d,rr⟩ := plus r r
  have small := bound n l r hn bn hl nl cover ln
  obtain ⟨a,t,v,g,x,h,edge,na,lu,vg,mg,nd,box⟩ :=
    bcn_backward_run w data hl hm cover rr small total
  have rm := cd_axis w hm
  obtain ⟨A,ma,_⟩ := am_total w rm a
  obtain ⟨T,mt,_⟩ := am_total w rm t
  obtain ⟨V,mv,_⟩ := am_total w rm v
  obtain ⟨S,hS,ls⟩ := cd_mul w hl hs
  have nr := packet_commute w ln nn ls
  have last := bq_box_mul w (be_self w hn) (small n a A hn (bo_inside w) edge.1 ma)
    (packet_commute w ma na mt) nr
  obtain ⟨Z,_,jS⟩ := cd_mul w hj hS
  have ih := (ri_double w two).mpr (ag_distrib w rr nr nr nd)
  have cost := ad_right w grp three ih am_one_left jS
  have whole := bq_box_diff w last box (ag_distrib w vg mv mg mt) (an_swap w cost)
  obtain ⟨U,mu,_⟩ := am_total w rm u
  obtain ⟨z,hz,js⟩ := cd_mul w hj hs
  have reduced := be_drop w hl nl hz (whole_mul w (.inl hm) hu mu)
    (packet_commute w mu lu mv) (packet_commute w js ls jS) whole
  exact be_drop w hj nj hs (whole_mul w (.inl hk) hu ku) (bhc_assoc w jk ku mu) js reduced

#print axioms bcn_backward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
