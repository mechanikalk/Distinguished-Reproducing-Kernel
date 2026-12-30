import OPGridWindow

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

/-- The input k is supplied after the exponent and its threshold.
    A shorter square scan supplies the divisor inside (2k)!. -/
theorem op_grid_uniform (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hh : rc_count Q e o h) :
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ k i s, rc_count Q e o k → Within Q e o z k → am_mul Q e o d k i → OPFact Q e o i s →
      ∃ a u v p, OPSilent Q e o a ∧ CountDvd Q e o a s ∧ am_mul Q e o h k u ∧
        rpow_at Q e o a t v ∧ rpow_at Q e o d u p ∧ Within Q e o p v := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  obtain ⟨g,hg,hg'⟩ := cd_mul w hh hl
  obtain ⟨c,hc,nc,scan⟩ := op_grid_square_scan w two three four hg
  obtain ⟨a,ha,cc⟩ := cd_mul w hc hc
  obtain ⟨z,hz,da⟩ := cd_mul w hd ha
  refine ⟨z,hz,aq_live w da (roc_live w (count_one w) two) (aq_live w cc nc nc),?_⟩
  intro k i s hk low dk fac
  obtain ⟨n,b,j,x,hn,nn,sq,cb,dj,jk,lj,kx⟩ := op_grid_window w two three four hc nc cc da hk low
  have hj := count_mul w hd (count_mul w hn hn sq) dj
  obtain ⟨m,hm,dm⟩ := cd_mul w hd hj
  obtain ⟨r,small⟩ := op_fact_exists w hm
  obtain ⟨A,q,v,y,silent,ar,gj,cube,dy,yv⟩ := scan n b j m r hn nn sq cb dj dm small
  have rs := op_grid_prefix w small fac (op_within_mul w hd jk dm dk)
  obtain ⟨u,p,hu,du,pv⟩ := op_grid_extend w two hh hg' hk lj kx gj dy yv
  exact ⟨A,u,v,p,silent,cd_trans w ar rs,hu,cube,du,pv⟩

#print axioms op_grid_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
