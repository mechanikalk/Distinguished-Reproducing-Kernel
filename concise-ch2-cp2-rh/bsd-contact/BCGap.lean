import BPCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f q U j a r A b t B h : X}

/-- The same gap carries r to t and the remainder B to A after
    multiplication by r. The comparison also holds for coincident rows. -/
theorem bc_gap (w : rw_marked Q e o f M D P)
    (left : BPColumn Q e o q U j a r A) (right : BPColumn Q e o q U j b t B)
    (aa : IntrinsicSum Q a a h) (ht : IntrinsicSum Q h t U) :
    am_mul Q e o r t A ↔ am_mul Q e o r r B := by
  have grp := an_group w
  obtain ⟨_,_,_,_,qa,sa,_⟩ := id left
  obtain ⟨_,_,_,_,qb,sb,_⟩ := id right
  obtain ⟨_,ab⟩ := grp.reversible.toProbeSum.total a b
  obtain ⟨d,ad⟩ := grp.reversible.onto a b
  have rd := az_diff_axis w (ad_axis w sa) (ad_axis w sb) ad
  obtain ⟨_,dr,_⟩ := am_total w rd r
  have gap := bp_gap w left right ab (bp_rotate w aa ht qa qb ab) ad dr
  have step := bp_sum w qa qb ad
  constructor
  · intro rt
    have rr := ad_axis w rt
    obtain ⟨_,sq,_⟩ := am_total w rr r
    have sum := ag_distrib w step sq (aq_comm w dr rr) rt
    exact am_move w sq am_refl am_refl (grp.cancel (an_swap w sum) (an_swap w gap) am_refl)
  intro sq
  have rr := ad_axis w sq
  obtain ⟨_,rt,_⟩ := am_total w rr t
  exact am_move w rt am_refl am_refl (grp.single (ag_distrib w step sq (aq_comm w dr rr) rt) gap)

#print axioms bc_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
