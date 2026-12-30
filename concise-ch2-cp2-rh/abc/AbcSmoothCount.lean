import AbcSmoothPairs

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

/-- A single threshold for d covers the full label range and every
    exponent k. Each ordered sum is counted with all its labels. -/
theorem abc_smooth_count (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dg : IntrinsicSum Q d e g) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s k l y, rc_count Q e o s → Smaller Q e o T s →
        rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
        rpow_at Q e o s g y →
        ∃ V z, rc_count Q e o V ∧ rpow_at Q e o V d z ∧ Smaller Q e o z y ∧
          AbcAtMost Q e o V (AbcSmoothEntry Q e o s k l) := by
  obtain ⟨T,hT,nT,all⟩ := abc_smooth_budget w hd nd
  refine ⟨T,hT,nT,?_⟩
  intro s k l y hs Ts hk nk kl sg
  have more := Ts
  obtain ⟨i,hi,_,Ti⟩ := more
  have ns := abc_add_live w hT hi nT Ti
  obtain ⟨x,sd,hx,nx,_⟩ := abc_power w hs ns hd
  obtain ⟨V,z,hV,_,Vd,zy,cap⟩ := all s k l x y hs Ts hk nk kl hx nx ((rpow_step w sd dg).mp sg)
  obtain ⟨u,_,ss⟩ := cd_mul w hs hs
  refine ⟨V,z,hV,Vd,zy,abc_fewer cap ?_⟩
  intro a b j hit
  obtain ⟨_,_,hj,nj,q,hq,_,jq⟩ := abc_smooth_entry w hk nk kl hs ns ss hit
  obtain ⟨v,jd,_⟩ := abc_power w hj nj hd
  exact ⟨hit,v,jd,abc_power_mono w hj hs ⟨q,hq,jq⟩ jd sd⟩

/-- The desired square comparison already holds for all labels
    whose fourth power is at most s. The threshold is independent of k. -/
theorem abc_smooth_small (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (four : IntrinsicSum Q i i d) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s k l, rc_count Q e o s → Smaller Q e o T s →
        rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
        ∃ V z, rc_count Q e o V ∧ am_mul Q e o V V z ∧ Smaller Q e o z s ∧
          AbcAtMost Q e o V (fun a b j => AbcSmoothEntry Q e o s k l a b j ∧
            ∃ v, rpow_at Q e o j d v ∧ Within Q e o v s) := by
  have hi := rc_succ (count_one w) two
  obtain ⟨T,hT,nT,all⟩ := abc_smooth_budget w (count_add w hi hi four)
    (abc_add_live w hi hi (roc_live w (count_one w) two) four)
  refine ⟨T,hT,nT,?_⟩
  intro s k l hs Ts hk nk kl
  have more := Ts
  obtain ⟨a,ha,_,Ta⟩ := more
  have ns := abc_add_live w hT ha nT Ta
  obtain ⟨y,_,ss⟩ := cd_mul w hs hs
  obtain ⟨V,u,hV,_,Vd,uy,cap⟩ := all s k l s y hs Ts hk nk kl hs ns ss
  obtain ⟨z,hz,VV⟩ := cd_mul w hV hV
  have Vi := rpow_succ (rpow_one w (cd_axis w hV)) two VV
  have zz := (rpow_add_iff w Vi Vi four).mp Vd
  exact ⟨V,z,hV,VV,(abc_order w hs hz).resolve_left fun sz =>
    read_no_back w uy (abc_mul_mono w hs hz sz sz ss zz),cap⟩

#print axioms abc_smooth_count
#print axioms abc_smooth_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
