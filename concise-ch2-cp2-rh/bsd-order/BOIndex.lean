import BORepeat

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X}

/-- At the unit the filtered sum has one term. -/
theorem bo_initial (w : rw_marked Q e o f M D P)
    (hit : CountDvd Q e o e d) (unit : F e e) : BOScan Q e o F d e e := by
  have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact bo_next (rc_null am_refl) (bo_start am_refl am_refl) z (.inl ⟨hit,e,unit,z⟩)

/-- The coefficient at two is omitted. Each divisor scan puts back
    one copy of the unit at exactly this input. -/
theorem bo_index (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (unit : F e e) (blank : F n o) (path : BORepeat Q e o F k G) :
    G e e ∧ ∃ u, G n u ∧ SameRow Q u k := by
  have hn := rc_succ (count_one w) two
  have en : CountDvd Q e o e n := ⟨n,hn,am_one_left⟩
  refine path (fun j H => H e e ∧ ∃ x, H n x ∧ SameRow Q x j)
    (fun _ jo => ⟨unit,o,blank,am_rev jo⟩) ?_
  rintro a b H ⟨one,x,hx,xa⟩ ab
  have xb := (ag_rows w (am_rev xa) am_refl am_refl).mp ab
  exact ⟨bo_initial w (cd_self w (count_one w)) one,b,
    bo_next (count_one w) (bo_initial w en one) two
      (.inl ⟨cd_self w hn,x,hx,an_swap w xb⟩),am_refl⟩

theorem bo_second (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (unit : F e e) (blank : F n o)
    (path : BORepeat Q e o F k G) (nk : IntrinsicSum Q n k t) :
    BOTotal Q e o G n t := by
  obtain ⟨one,x,hx,xk⟩ := bo_index w two unit blank path
  have h := count_one w
  have ez := cd_zero w h am_refl
  have nz := cd_zero w (rc_succ h two) am_refl
  have first := bo_initial w ez one
  obtain ⟨r,ex⟩ := (an_group w).reversible.toProbeSum.total e x
  have ex' := (ag_rows w am_refl xk am_refl).mp ex
  have step := bo_next h first two (.inl ⟨nz,x,hx,ex⟩)
  exact bo_next h (bo_initial w ez first) two (.inl ⟨nz,r,step,az_rotate w two ex' nk⟩)

/-- If the inputs have the common unit and omission, the totals
    recover both the number of passes and the original readings. -/
theorem bo_recover (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (src : BOData Q e o F) (out : BOData Q e o H)
    (fe : F e e) (fo : F n o) (he : H e e) (ho : H n o)
    (left : BORepeat Q e o F j G) (right : BORepeat Q e o H k I) :
    BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o I) ↔
      SameRow Q j k ∧ BOAgree Q e o F H := by
  have total := bo_total_iff w (bo_layer w src left).2 (bo_layer w out right).2
  constructor
  · intro eq
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨u,nj⟩ := plus n j
    obtain ⟨v,nk⟩ := plus n k
    have uv := eq n u v (rc_succ (count_one w) two) (roc_live w (count_one w) two)
      (bo_second w two fe fo left nj) (bo_second w two he ho right nk)
    have jk := (an_group w).cancel nj nk uv
    exact ⟨jk,(bo_layers w src out left right jk).mp (total.mp eq)⟩
  rintro ⟨jk,same⟩
  exact total.mpr ((bo_layers w src out left right jk).mpr same)

#print axioms bo_initial
#print axioms bo_index
#print axioms bo_second
#print axioms bo_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
