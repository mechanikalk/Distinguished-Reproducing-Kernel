import OPCoverCost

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

/-- Fix the multiplier m in advance. At some odd k the unavailable
    part of (2k)! outruns a cube covering every count through mk. -/
theorem op_cover_select (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ k i b a n c y, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ am_mul Q e o d k i ∧
      OPFact Q e o i b ∧ OPSilent Q e o a ∧ CountDvd Q e o a b ∧ am_mul Q e o m k n ∧
      rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rpow_at Q e o c t y ∧ Smaller Q e o y a ∧
      ∀ x, rc_count Q e o x → (¬ SameRow Q x o) → Within Q e o x n → CountDvd Q e o x c := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨r,hr,lm⟩ := cd_mul w hl hm
  obtain ⟨s,hs,tr⟩ := cd_mul w ht hr
  obtain ⟨b,hb,ts⟩ := cd_mul w ht hs
  obtain ⟨h,bh⟩ := (an_group w).reversible.toProbeSum.total b e
  obtain ⟨k,i,a,f',u,v,p,hk,ok,di,fact,ha,af,hu,cube,du,pv⟩ :=
    op_silent_far w two three four (rc_succ hb bh)
  have nk : ¬ SameRow Q k o := fun ko => ok (cd_zero w hd ko)
  obtain ⟨n,hn,mk⟩ := cd_mul w hm hk
  obtain ⟨j,hj,ln⟩ := cd_mul w hl hn
  obtain ⟨x,_,dj,_⟩ := rpow_total w (cd_axis w hd) hj
  obtain ⟨c,hc,nc,cx,all⟩ := op_short_cover w two three four hn (aq_live w mk nm nk) ln dj
  obtain ⟨y,_,ct,_⟩ := rpow_total w (cd_axis w hc) ht
  exact ⟨k,i,f',a,n,c,y,hk,nk,di,fact,ha,af,mk,hc,nc,ct,
    op_cover_cost w two three hk nk lm tr ts bh mk hu ln dj hc cx ct ha.1 cube du pv,all⟩

#print axioms op_cover_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
