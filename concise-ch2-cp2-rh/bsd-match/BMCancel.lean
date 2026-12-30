import BGPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r t v h A B R E F : X}

/-- Distinct multipliers cannot produce the same nonzero change
    when the second input moves from v to R. -/
theorem bm_cancel (w : rw_marked Q e o f M D P)
    (ne : ¬ SameRow Q r t) (ra : am_mul Q e o r v A) (tb : am_mul Q e o t v B)
    (rx : am_mul Q e o r R E) (ty : am_mul Q e o t R F)
    (ah : IntrinsicSum Q A h E) (bh : IntrinsicSum Q B h F) :
    SameRow Q h o ∧ SameRow Q v R := by
  have grp := an_group w
  obtain ⟨d,vd⟩ := grp.reversible.onto v R
  obtain ⟨_,rd,_⟩ := am_total w (ad_axis w ra) d
  obtain ⟨_,td,_⟩ := am_total w (ad_axis w tb) d
  have rh := am_move w rd am_refl am_refl (grp.cancel (ag_distrib w vd ra rd rx) ah am_refl)
  have th := am_move w td am_refl am_refl (grp.cancel (ag_distrib w vd tb td ty) bh am_refl)
  have dz := (ro_cases w d).resolve_right (fun nd => ne (ho_cancel w nd rh th))
  exact ⟨(am_zero w rh).mpr (.inr dz),(rc_add_zero w dz).mp vd⟩

#print axioms bm_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
