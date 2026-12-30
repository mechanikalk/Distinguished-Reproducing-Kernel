import AbcSmoothLinear
import AbcSmoothFill
import AbcSmoothRound
import AbcSmoothReach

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

/-- With l = k+1 and a threshold T for the linear listing bound,
    the single coefficient (T+2l)^l suffices for every coprime pair. -/
theorem abc_smooth_backward (w : rw_marked Q e o f M D P)
    (target : AbcSmoothLinear Q e o) : AbcUniform Q e o := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  have hl := rc_succ hk kl
  have nl := roc_live w hk kl
  obtain ⟨T,hT,nT,all⟩ := target k l hk nk kl
  obtain ⟨L,ll⟩ := plus l l
  obtain ⟨B,TL⟩ := plus T L
  have hL := count_add w hl hl ll
  have hB := count_add w hT hL TL
  have nB := abc_add_live w hT hL nT TL
  obtain ⟨H,Bl,hH,nH,_⟩ := abc_power w hB nB hl
  refine ⟨H,hH,nH,?_⟩
  rintro a b c n r x y v point ⟨ck,⟨l',kl',rl'⟩,Hy⟩
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have rl := rpow_move w rl' am_refl ((an_group w).single kl' kl) am_refl
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  rcases abc_order w hx hy with xy|yx
  · exact within_trans w xy (divisor_within w hy (aq_live w Hy nH (abc_power_live w hr nr rl))
      ⟨H,hH,aq_comm w Hy (cd_axis w hy)⟩)
  obtain ⟨s,z,p,u,hs,ns,rs,hp,pr,pl,sl,ux,xz⟩ := abc_smooth_round w hr nr hx hl nl rl yx
  obtain ⟨R,hR,Br⟩ := cd_mul w hB hr
  refine within_trans w xz (abc_power_mono w hs hR ?_ sl ((rpow_product w Br Bl rl).mpr Hy))
  rcases abc_order w hs hT with sT|Ts
  · have TB : Within Q e o T B := ⟨L,hL,TL⟩
    exact within_trans w (within_trans w sT TB) (divisor_within w hB (aq_live w Br nB nr)
      ⟨r,hr,Br⟩)
  obtain ⟨t,_,lr⟩ := cd_mul w hl hr
  obtain ⟨h,_,Lr⟩ := cd_mul w hL hr
  have tt := ad_right w (an_group w) ll lr lr Lr
  have diff := abc_smooth_reach w point kl ck rl yx
  have sh := abc_smooth_fill w point diff hk kl ck hs ns rs hp pr pl sl ux xz lr tt (all s hs Ts)
  exact within_trans w sh (abc_mul_mono w hL hr ⟨T,hT,an_swap w TL⟩
    (abc_within_self w r) Lr Br)

theorem abc_smooth_linear_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcSmoothLinear Q e o :=
  ⟨fun uniform => abc_smooth_linear w (abc_smooth_forward w uniform),abc_smooth_backward w⟩

theorem abc_smooth_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcSmoothTarget Q e o :=
  ⟨abc_smooth_forward w,fun target => abc_smooth_backward w (abc_smooth_linear w target)⟩

#print axioms abc_smooth_backward
#print axioms abc_smooth_linear_iff
#print axioms abc_smooth_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
