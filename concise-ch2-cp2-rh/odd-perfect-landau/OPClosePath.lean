import OPCloseFour

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Remove one edge at a specified predecessor count. The retained
    path can use the requested representative of its last index. -/
theorem op_close_previous (w : rw_marked Q e o f M D P)
    (path : OPShiftPath Q e o d b y x k) (hi : rc_count Q e o i)
    (ie : IntrinsicSum Q i e k) :
    ∃ u, OPShiftPath Q e o d b y u i ∧ OPShiftEdge Q e o d u x := by
  obtain ⟨u,n,pre,edge,_,ne⟩ :=
    (op_shift_last path).resolve_left (fun start => roc_live w hi ie start.2)
  refine ⟨u,?_,edge⟩
  intro S base step
  refine pre (fun v j => ∀ k, SameRow Q j k → S v k) ?_ ?_ i (rc_injective w ne ie am_refl)
  · exact fun j jo k jk => base k (am_trans (am_rev jk) jo)
  intro a c j k ih edge' cut je l kl
  exact step a c j l (ih j am_refl) edge' cut ((ag_rows w am_refl am_refl kl).mp je)

/-- Every four edges give a strict factor of three. At length zero
    the initial and final inputs agree by rows. -/
theorem op_close_path_bounds (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hm : rc_count Q e o m) (path : OPShiftPath Q e o d b y x k) (hy : rc_count Q e o y)
    (lm : am_mul Q e o l m k) (tm : rpow_at Q e o t m a) (ay : am_mul Q e o a y z) :
    Within Q e o z x ∧ ((¬ SameRow Q m o) → Smaller Q e o z x) := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have plus := (an_group w).reversible.toProbeSum.total
  refine rc_induct hm (fun m => ∀ x k a z, OPShiftPath Q e o d b y x k →
    am_mul Q e o l m k → rpow_at Q e o t m a → am_mul Q e o a y z →
    Within Q e o z x ∧ ((¬ SameRow Q m o) → Smaller Q e o z x)) ?_ ?_ x k a z path lm tm ay
  · intro m mo x k a z path lm tm ay
    have ko := (am_zero w lm).mpr (.inr mo)
    have zero : rc_count Q e o k ∧ (SameRow Q k o → SameRow Q x y) := by
      refine path (fun v j => rc_count Q e o j ∧ (SameRow Q j o → SameRow Q v y)) ?_ ?_
      · exact fun _ io => ⟨rc_null io,fun _ => am_refl⟩
      exact fun _ _ _ _ ih _ _ ie => ⟨rc_succ ih.1 ie,fun jo => (roc_live w ih.1 ie jo).elim⟩
    have ae := rpow_congr w tm (rpow_zero (cd_axis w ht)) am_refl mo
    have zy := am_congr w ay am_one_left ae am_refl
    exact ⟨⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans zy (am_rev (zero.2 ko)))⟩,
      fun nm => (nm mo).elim⟩
  intro i m hi ih ie x k a z path lm tm ay
  obtain ⟨n,hn,li⟩ := cd_mul w hl hi
  have nl := ag_distrib w ie li (am_one_right w (cd_axis w hl)) lm
  obtain ⟨j,ne⟩ := plus n e
  obtain ⟨r,nd⟩ := plus n d
  obtain ⟨s,nt⟩ := plus n t
  have jr := (rc_add_step w two ne).mp nd
  have rs := (rc_add_step w three nd).mp nt
  have sk := (rc_add_step w four nt).mp nl
  have hj := rc_succ hn ne
  have hr := rc_succ hj jr
  obtain ⟨C,pc,cx⟩ := op_close_previous w path (rc_succ hr rs) sk
  obtain ⟨B,pb,bc⟩ := op_close_previous w pc hr rs
  obtain ⟨A,pa,ab⟩ := op_close_previous w pb hj jr
  obtain ⟨u,pre,ua⟩ := op_close_previous w pa hn ne
  obtain ⟨v,_,tu⟩ := cd_mul w ht ua.1
  have vx := op_close_four w two three four ua ab bc cx tu
  obtain ⟨g,_,ti,_⟩ := rpow_total w (cd_axis w ht) hi
  obtain ⟨h,_,gy⟩ := cd_mul w (op_period_power_count w ht ti) hy
  have th := op_reassociate w ((rpow_step w ti ie).mp tm) gy ay
  have zv := op_within_mul w ht (ih u n g h pre li ti gy).1 th tu
  have hz := count_mul w (op_period_power_count w ht tm) hy ay
  have zx := op_limit_strict w hz cx.2.2.2.1.1 zv vx
  obtain ⟨j,hj,_,zj⟩ := id zx
  exact ⟨⟨j,hj,zj⟩,fun _ => zx⟩

#print axioms op_close_previous
#print axioms op_close_path_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
