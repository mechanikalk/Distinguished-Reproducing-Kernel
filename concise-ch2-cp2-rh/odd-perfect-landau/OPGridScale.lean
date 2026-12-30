import OPGridPeak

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

/-- The fixed cost of the grid with four blocks, expressed in
    the same products and powers as the scan. It reads 2^12 · 128^8. -/
def OPGridScale (Q : X → X → Prop) (e o d t l a : X) : Prop :=
  ∃ u v w i j p q, am_mul Q e o l l u ∧ am_mul Q e o u l v ∧ am_mul Q e o d v w ∧
    am_mul Q e o d l i ∧ am_mul Q e o t l j ∧ rpow_at Q e o d j p ∧
    rpow_at Q e o w i q ∧ am_mul Q e o p q a

theorem op_grid_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) :
    ∃ a, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ OPGridScale Q e o d t l a := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nd := roc_live w (count_one w) two
  have nl := roc_live w ht four
  obtain ⟨u,hu,ll⟩ := cd_mul w hl hl
  obtain ⟨v,hv,ul⟩ := cd_mul w hu hl
  obtain ⟨g,hg,dv⟩ := cd_mul w hd hv
  have ng := aq_live w dv nd (aq_live w ul (aq_live w ll nl nl) nl)
  obtain ⟨i,hi,dl⟩ := cd_mul w hd hl
  obtain ⟨j,hj,tl⟩ := cd_mul w ht hl
  obtain ⟨p,_,dp,_⟩ := rpow_total w (cd_axis w hd) hj
  obtain ⟨q,_,gq,_⟩ := rpow_total w (cd_axis w hg) hi
  obtain ⟨a,ha,pq⟩ := cd_mul w (op_period_power_count w hd dp) (op_period_power_count w hg gq)
  exact ⟨a,ha,aq_live w pq (op_pow_live w nd dp) (op_pow_live w ng gq),
    u,v,g,i,j,p,q,ll,ul,dv,dl,tl,dp,gq,pq⟩

#print axioms OPGridScale
#print axioms op_grid_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
