import AbcOccurrenceStrip

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p i j x y z n t v : X}

/-- Every multiplicity of a prime occurring in n divides t. -/
def AbcOccurrenceCover (Q : X → X → Prop) (e o n t : X) : Prop :=
  ∀ p j, CountPrime Q e o p → CountDvd Q e o p n →
    CountMultiplicity Q e o p n j → CountDvd Q e o j t

/-- Restoring p^j adds the multiplicity j and preserves each other
    multiplicity. Multiplying the old common multiple by j covers both. -/
theorem abc_occurrence_cover (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (pi' : rpow_at Q e o p i x) (px : am_mul Q e o p x y)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (yz : am_mul Q e o y z n) (fresh : ¬ CountDvd Q e o p z)
    (ht : rc_count Q e o t) (old : AbcOccurrenceCover Q e o z t)
    (jt : am_mul Q e o j t v) : AbcOccurrenceCover Q e o n v := by
  intro q k hq qn tk
  have power := multiplicity_power w hp (rpow_succ pi' ij px) q
  obtain ⟨l,tl⟩ := tally_exists w (hit_weight w q) hz nz
  rcases hs_row_cases w p q with pq|diff
  · have lo := (hs_row_cases w l o).resolve_right (fun nl =>
      fresh (cd_move w ((multiplicity_support w hq tl).mpr nl) (am_rev pq) am_refl))
    have jl : IntrinsicSum Q j l j := (rc_add_zero w lo).mpr am_refl
    have jk := tally_unique w (hit_weight w q) (tally_product w (power.1 pq) tl yz jl) tk
    exact ⟨t,ht,am_move w jt jk am_refl am_refl⟩
  have ol := ((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1
  have lk := tally_unique w (hit_weight w q) (tally_product w (power.2 diff) tl yz ol) tk
  have zk := tally_move w tl am_refl lk
  have qz := (multiplicity_support w hq zk).mpr ((multiplicity_support w hq tk).mp qn)
  exact cd_trans w (old q k hq qz zk) ⟨j,rc_succ hi ij,aq_comm w jt (cd_axis w ht)⟩

#print axioms AbcOccurrenceCover
#print axioms abc_occurrence_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
