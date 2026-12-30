import CountReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c r x y z : X}

/-- If a and b are successors, the predecessor h of their sum satisfies
    h + (a-1)(b-1) = ab. The same witnesses include the case of a unit. -/
theorem abc_predecessor_product (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o)
    (add : IntrinsicSum Q a b c) (ab : am_mul Q e o a b x) :
    ∃ u v h t, rc_count Q e o u ∧ rc_count Q e o v ∧
      IntrinsicSum Q u e a ∧ IntrinsicSum Q v e b ∧
      IntrinsicSum Q h e c ∧ am_mul Q e o u v t ∧ IntrinsicSum Q h t x := by
  obtain ⟨u,hu,ua⟩ := (rc_cases ha).resolve_left na
  obtain ⟨v,hv,vb⟩ := (rc_cases hb).resolve_left nb
  obtain ⟨h,uh⟩ := (an_group w).reversible.toProbeSum.total u b
  obtain ⟨t,_,uv⟩ := cd_mul w hu hv
  obtain ⟨j,_,ub⟩ := cd_mul w hu hb
  have he := an_swap w (az_rotate w (an_swap w ua) uh add)
  have tu := ag_distrib w vb uv (am_one_right w (cd_axis w hu)) ub
  have jb := ad_right w (an_group w) ua ub am_one_left ab
  exact ⟨u,v,h,t,hu,hv,ua,vb,he,uv,an_swap w (az_rotate w tu uh jb)⟩

/-- If r were below c it would be at most the predecessor of c, hence
    at most x = ab. Then r² ≤ xr < xc would contradict xc ≤ r². -/
theorem abc_height (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hr : rc_count Q e o r)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o)
    (add : IntrinsicSum Q a b c) (ab : am_mul Q e o a b x)
    (xc : am_mul Q e o x c y) (rr : am_mul Q e o r r z)
    (le : Within Q e o y z) : Within Q e o c r := by
  rcases rc_distance w (count_add w ha hb add) hr with ⟨g,hg,cg|rg⟩
  · exact ⟨g,hg,cg⟩
  rcases hs_row_cases w g o with go|ng
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w go).mp rg))⟩
  obtain ⟨u,v,h,t,hu,hv,_,_,he,uv,ht⟩ := abc_predecessor_product w ha hb na nb add ab
  obtain ⟨d,hd,dg⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨l,rd⟩ := (an_group w).reversible.toProbeSum.total r d
  have lh := rc_injective w ((rc_add_step w dg rd).mp rg) he am_refl
  have rh : Within Q e o r h := ⟨d,hd,(ag_rows w am_refl am_refl lh).mp rd⟩
  obtain ⟨k,hk,rk⟩ := within_trans w rh
    (show Within Q e o h x from ⟨t,count_mul w hu hv uv,ht⟩)
  have hx := count_mul w ha hb ab
  obtain ⟨j,_,xr⟩ := cd_mul w hx hr
  obtain ⟨m,hm,kr⟩ := cd_mul w hk hr
  obtain ⟨n,hn,xg⟩ := cd_mul w hx hg
  have zj : Within Q e o z j := ⟨m,hm,ad_right w (an_group w) rk rr kr xr⟩
  have jy : Smaller Q e o j y :=
    ⟨n,hn,aq_live w xg (aq_live w ab na nb) ng,ag_distrib w rg xr xg xc⟩
  exact (read_no_back w jy (within_trans w le zj)).elim

#print axioms abc_predecessor_product
#print axioms abc_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
