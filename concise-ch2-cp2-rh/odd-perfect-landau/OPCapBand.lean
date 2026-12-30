import OPCapFixed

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


/-- A single cap works for all positive multipliers through V,
    regardless of the names used for those rows. -/
theorem op_cap_band {V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hV : rc_count Q e o V) :
    ∃ D', rc_count Q e o D' ∧ ∀ v, OPResidueBand Q e o V v → OPCapAt Q e o d v D' := by
  refine rc_induct hV (fun t => ∃ z, rc_count Q e o z ∧
    ∀ v, OPResidueBand Q e o t v → OPCapAt Q e o d v z) ?_ ?_
  · intro t to'
    refine ⟨o,rc_null am_refl,?_⟩
    rintro v ⟨hv,nv,g,hg,vg⟩
    exact (nv (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl to').mp vg)).1).elim
  intro i j hi prev ij
  obtain ⟨r,hr,early⟩ := prev
  obtain ⟨s,hs,last⟩ := op_cap_fixed w two (rc_succ hi ij) (roc_live w hi ij)
  obtain ⟨u,rs⟩ := (an_group w).reversible.toProbeSum.total r s
  refine ⟨u,count_add w hr hs rs,?_⟩
  intro v band n c t p k a m j' y read odd perfect hp pow nk am free base va
  rcases hs_row_cases w v j with eq|ne
  · exact within_trans w (last n c t p k a m j' y read odd perfect hp pow nk am free base
      (am_move w va eq am_refl am_refl)) ⟨r,hr,an_swap w rs⟩
  exact within_trans w (early v ((op_band_remove w ij).mpr ⟨band,ne⟩)
    n c t p k a m j' y read odd perfect hp pow nk am free base va) ⟨s,hs,rs⟩

#print axioms op_cap_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
