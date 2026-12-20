import AbcOccurrenceCover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n r u s v t : X}

/-- Passing from n to rad(u)u preserves each multiplicity above one.
    Every omitted multiplicity is one, which divides any count. -/
theorem abc_occurrence_reduce (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (rad : AbcRadical Q e o n r)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (ru : am_mul Q e o r u n)
    (support : AbcRadical Q e o u s) (su : am_mul Q e o s u v)
    (ht : rc_count Q e o t) (cover : AbcOccurrenceCover Q e o v t) :
    AbcOccurrenceCover Q e o n t := by
  intro p j hp pn tj
  have pr := (((abc_radical_iff w hn nn).mp rad).2.2 p hp).1 pn
  obtain ⟨i,ti⟩ := tally_exists w (hit_weight w p) hu nu
  obtain ⟨k,ei⟩ := (an_group w).reversible.toProbeSum.total e i
  have kj := tally_unique w (hit_weight w p) (tally_product w pr ti ru ei) tj
  have ej := (ag_rows w am_refl am_refl kj).mp ei
  rcases cd_decide w hp.1 hu with pu|miss
  · have ps := (((abc_radical_iff w hu nu).mp support).2.2 p hp).1 pu
    have pv := cd_trans w pu (show CountDvd Q e o u v from
      ⟨s,support.1,aq_comm w su (cd_axis w hu)⟩)
    exact cover p j hp pv (tally_product w ps ti su ej)
  have io := (hs_row_cases w i o).resolve_right (fun ni =>
    miss ((multiplicity_support w hp ti).mpr ni))
  exact ⟨t,ht,am_move w am_one_left ((rc_add_zero w io).mp ej) am_refl am_refl⟩

#print axioms abc_occurrence_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
