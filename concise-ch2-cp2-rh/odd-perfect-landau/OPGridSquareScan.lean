import OPGridMass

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

/-- Fix the requested exponent per step before selecting the input.
    Every square above the resulting threshold works. -/
theorem op_grid_square_scan (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hh : rc_count Q e o h) :
    ∃ c, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧
    ∀ n b k i s, rc_count Q e o n → (¬ SameRow Q n o) → am_mul Q e o n n b →
      Within Q e o c b → am_mul Q e o d b k → am_mul Q e o d k i → OPFact Q e o i s →
      ∃ a u v p, OPSilent Q e o a ∧ CountDvd Q e o a s ∧ am_mul Q e o h k u ∧
        rpow_at Q e o a t v ∧ rpow_at Q e o d u p ∧ Within Q e o p v := by
  have hd := rc_succ (count_one w) two
  obtain ⟨g,hg,ng,scale⟩ := op_grid_scale w two three four
  obtain ⟨m,hm,dh⟩ := cd_mul w hd hh
  obtain ⟨y,_,powD,_⟩ := rpow_total w (cd_axis w hd) hm
  obtain ⟨c,hc,dc⟩ := cd_mul w hg (op_period_power_count w hd powD)
  have nc := aq_live w dc ng (op_pow_live w (roc_live w (count_one w) two) powD)
  refine ⟨c,hc,nc,?_⟩
  intro n b k i s hn nn square cb dk di fac
  have hb := count_mul w hn hn square
  have li := am_compose w (op_four w two three four) dk di
  obtain ⟨x,_,self,_⟩ := rpow_total w (cd_axis w hb) hb
  obtain ⟨z,_,gb,_⟩ := rpow_total w (cd_axis w hg) hb
  obtain ⟨a,v,r,ha,as',cube,vr,bound⟩ := op_grid_mass w two three four scale hn nn square li fac self gb
  obtain ⟨u,hu',hu⟩ := cd_mul w hh (count_mul w hd hb dk)
  obtain ⟨p,_,du,_⟩ := rpow_total w (cd_axis w hd) hu'
  exact ⟨a,u,v,p,ha,as',hu,cube,du,op_grid_threshold w two hb hh hg ng dk hu dh powD dc cb
    self gb (op_period_power_count w ha.1 cube) vr bound du⟩

#print axioms op_grid_square_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
