import OPRootAdvance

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

/-- A whole scan advances at once. Its first total changes from
    x to z x + y, with y the sum of the old second column. -/
theorem op_root_trace_step (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hz : rc_count Q e o z) (hp : rc_count Q e o p)
    (trace : OPRootTrace Q e o q z p b m x y)
    (qp : am_mul Q e o q p k) (zb : am_mul Q e o z b l) :
    ∃ i t h, am_mul Q e o z x i ∧ IntrinsicSum Q i y t ∧ OPRootTrace Q e o q z k l m t h := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine trace (fun j x y => ∃ i t h, am_mul Q e o z x i ∧ IntrinsicSum Q i y t ∧
    OPRootTrace Q e o q z k l j t h) ?_ ?_
  · intro j x y jo xo yo
    exact ⟨o,o,o,am_move w (am_zero_right w (cd_axis w hz)) am_refl (am_rev xo) am_refl,
      (rc_add_zero w yo).mpr am_refl,fun _ base _ => base j o o jo am_refl am_refl⟩
  intro a c r v u t x h y prev ac qr pv line tu hv
  obtain ⟨i,s,j,zt,ih,prior⟩ := prev
  have hr := op_period_power_count w hq qr
  have hv' := op_period_power_count w hp pv
  obtain ⟨g,_,rv⟩ := cd_mul w hr hv'
  obtain ⟨d,n,zu,dv,next⟩ := op_root_advance w hr hz hv' line zb rv
  obtain ⟨p',zx,_⟩ := am_total w (cd_axis w hz) x
  obtain ⟨s',sn⟩ := plus s n
  obtain ⟨j',jg⟩ := plus j g
  have py := op_grid_add w ih dv sn (ag_distrib w tu zt zu zx) hv
  exact ⟨p',s',j',zx,py,op_root_push prior ac qr ((rpow_product w qp qr pv).mpr rv) next sn jg⟩

#print axioms op_root_trace_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
