import OPClassFar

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

/-- A positive multiple of d cannot lie between g(d+1) and kd-k²
    when k is the successor of g. -/
theorem op_class_multiple (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (nu : ¬ SameRow Q u o) (du : CountDvd Q e o d u)
    (de : IntrinsicSum Q d e r) (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e k)
    (gr : am_mul Q e o g r y) (yu : Within Q e o y u)
    (kk : am_mul Q e o k k h) (kd : am_mul Q e o k d l)
    (uh : IntrinsicSum Q u h m) (ml : Within Q e o m l) : False := by
  obtain ⟨c,hc,dc⟩ := du
  have hk := rc_succ hg ge
  have nk := roc_live w hg ge
  rcases op_bound w hc hg with cg|⟨a,ha,na,ga⟩
  · obtain ⟨v,_,dg⟩ := cd_mul w hd hg
    have vg := ag_distrib w de (aq_comm w dg (cd_axis w hg)) (am_one_right w (cd_axis w hg)) gr
    have uv := op_within_mul w hd cg dc dg
    have vu := within_trans w (show Within Q e o v y from ⟨g,hg,vg⟩) yu
    have eq := (am_cancel w nd dc dg).mpr (count_bound_antisymm w uv vu)
    have ng : ¬ SameRow Q g o := fun go' => nu ((am_zero w dc).mpr (.inr (am_trans eq go')))
    exact read_no_back w ⟨g,hg,ng,vg⟩ (within_trans w yu uv)
  obtain ⟨b,hb,be⟩ := (rc_cases ha).resolve_left na
  have kc : Within Q e o k c := ⟨b,hb,bezout_translate w (an_swap w be) ge ga⟩
  have lu := op_within_mul w hd kc (aq_comm w kd (cd_axis w hd)) dc
  exact read_no_back w ⟨h,count_mul w hk hk kk,aq_live w kk nk nk,uh⟩ (within_trans w ml lu)

#print axioms op_class_multiple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
