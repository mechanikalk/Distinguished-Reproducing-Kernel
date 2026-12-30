import BIEuler
import BPContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j l m n p q t u z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- On one measured pair of columns, moving the shift from 1 to u
    changes the area by (u − 1)(u + 1 − c), including at u = 1. -/
theorem bd_local (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (pn : NormAt Q e o p n)
    (en : IntrinsicSum Q e n q) (val : HVAt Q C z z c t)
    (read : BIShift Q e o C z e b) (other : BIShift Q e o C z u m)
    (du : IntrinsicSum Q e d u) (cl : IntrinsicSum Q c l j)
    (uj : IntrinsicSum Q u e j) (ru : Aligned Q e u) :
    IntrinsicSum Q b c q ∧ (am_mul Q e o d l a ↔ IntrinsicSum Q b a m) := by
  have grp := an_group w
  have bc := bi_shift w hi seq pn am_unit val am_one_left am_one_left (an_swap w en) read
  have rd := az_diff_axis w am_unit ru du
  obtain ⟨x,uu,_⟩ := am_total w ru u
  obtain ⟨_,uc,_⟩ := am_total w ru c
  obtain ⟨_,dc,_⟩ := am_total w rd c
  obtain ⟨_,dj,_⟩ := am_total w rd j
  obtain ⟨_,nx⟩ := grp.reversible.toProbeSum.total n x
  have full := bi_shift w hi seq pn ru val uu uc nx other
  have sq := bp_square_gap w am_one_left uu (an_swap w uj) du dj
  have step := defect_assoc w (an_swap w en) sq nx
  have cross := ad_right w grp du am_one_left dc uc
  have gap : ∀ v, am_mul Q e o d l v → IntrinsicSum Q b v m := by
    intro v dl
    obtain ⟨_,bv⟩ := grp.reversible.toProbeSum.total b v
    have add := bp_grid w bc (an_swap w (ag_distrib w cl dc dl dj)) step bv cross
    have eq := grp.cancel (an_swap w add) (an_swap w full) am_refl
    exact (ag_rows w am_refl am_refl eq).mp bv
  refine ⟨bc,gap a,?_⟩
  intro ba
  obtain ⟨v,dl,_⟩ := am_total w rd l
  exact am_move w dl am_refl am_refl (grp.cancel (gap v dl) ba am_refl)

#print axioms bd_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
