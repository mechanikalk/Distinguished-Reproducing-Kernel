import AbcMirrorLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d j C : X}

/-- Keep the failed comparison of this lift and put its even leg first.
    Doubling the original product gives the common distance from the
    norm to the squares of the sum and of the gap. -/
theorem abc_ray_start (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (pick : AbcTriPick Q e o j C) :
    ∃ A B u z a b x y, AbcFirstPoint Q e o d j A B C ∧
      rc_count Q e o u ∧ rc_count Q e o z ∧ am_mul Q e o u u A ∧ am_mul Q e o z z C ∧
      rc_count Q e o a ∧ rc_count Q e o b ∧ am_mul Q e o a a x ∧ am_mul Q e o b b y ∧
      IntrinsicSum Q y u z ∧ IntrinsicSum Q z u x := by
  obtain ⟨s,l,P',Q',⟨g,b,h,n,r,d',B,A,m,point,two',_,lift⟩,jl,Cj,sl,miss⟩ := pick
  obtain ⟨a,_,u,z,i,k,t,_,_,_,_,_,gh',_,gh,du,gg,hh,ik,legs,out,_⟩ := lift
  obtain ⟨_,hu,hz,_,uu,zz⟩ := legs
  have hg := point.1
  have hb := point.2.1
  have hh' := (abc_positive w point).1
  have ha := count_add w hg hh' gh'
  have sum := point.2.2.2.2.2.1
  have dt := am_move w du ((an_group w).single two' two) am_refl am_refl
  have even : CountDvd Q e o d u := ⟨t,count_mul w hg hh' gh,dt⟩
  have fail : ¬ AbcEstimate Q e o C s j e :=
    fun bound => read_no_back w miss (bound P' Q' Q' ⟨Cj,⟨l,jl,sl⟩,am_one_left⟩)
  have first : AbcFirstPoint Q e o d j A B C :=
    ⟨cd_trans w even ⟨u,hu,uu⟩,m,s,abc_point_swap w out,fail⟩
  have dbl := (ri_double w two).mp dt
  obtain ⟨x,_,aa⟩ := cd_mul w ha ha
  obtain ⟨y,_,bb⟩ := cd_mul w hb hb
  obtain ⟨p,_,gb⟩ := cd_mul w hg hb
  obtain ⟨q,_,bh⟩ := cd_mul w hb hh'
  obtain ⟨v,ty⟩ := (an_group w).reversible.toProbeSum.total t y
  have ip := ag_distrib w sum gg gb gh
  have py := ag_distrib w sum (aq_comm w gb (cd_axis w hb)) bb bh
  have tq := ad_right w (an_group w) sum gh bh hh
  have iq := az_rotate w ip py ty
  have tv := az_rotate w tq (an_swap w iq) (an_swap w ik)
  have yu := az_rotate w (an_swap w ty) dbl (an_swap w tv)
  obtain ⟨G,_,ga⟩ := cd_mul w hg ha
  obtain ⟨H,_,ha'⟩ := cd_mul w hh' ha
  have it := ag_distrib w gh' gg gh ga
  have tk := ag_distrib w gh' (aq_comm w gh (cd_axis w hh')) hh ha'
  have zu := raq_medial w it (an_swap w tk) ik dbl (ad_right w (an_group w) gh' ga ha' aa)
  exact ⟨A,B,u,z,a,b,x,y,first,hu,hz,uu,zz,ha,hb,aa,bb,yu,zu⟩

#print axioms abc_ray_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
