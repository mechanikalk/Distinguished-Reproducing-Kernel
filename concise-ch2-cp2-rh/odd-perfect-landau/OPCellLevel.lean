import OPCellMiss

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

variable {G : X → X → Prop} {L W : X}

/-- A level is needed only for those primes which occur. The
    grid supplies both orientations of every hit at that level.
    Test their total against the same power of the chosen divisor. -/
theorem op_cell_collect_level (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (odd : ¬ CountDvd Q e o d n) (hq : rc_count Q e o q) (qn : CountDvd Q e o q n)
    (all : ∀ r i c u, CountPrime Q e o r → (¬ SameRow Q i o) → CountMultiplicity Q e o r q i →
      IntrinsicSum Q i e c → am_mul Q e o r c u → Within Q e o u L)
    (dl : am_mul Q e o d L z) (pow : rpow_at Q e o q z y) : CountDvd Q e o y W := by
  have nq : ¬ SameRow Q q o := by
    obtain ⟨b,_,qb⟩ := qn
    exact fun qo => roc_live w (count_mul w hx hx xx) ae ((am_zero w qb).mpr (.inl qo))
  apply (multiplicity_order w (op_period_power_count w hq pow) (op_pow_live w nq pow) hW nW).mpr
  intro r j k hr tj tk
  obtain ⟨i,ti⟩ := tally_exists w (hit_weight w r) hq nq
  have hi := tally_output w (hit_weight w r) ti
  obtain ⟨b,_,zb⟩ := cd_mul w (rpow_count pow) hi
  have bj := tally_unique w (hit_weight w r) (op_grid_level_power w ti pow zb) tj
  have zi := am_move w zb am_refl am_refl bj
  rcases hs_row_cases w i o with io|ni
  · have jo := (am_zero w zi).mpr (.inr io)
    exact ⟨k,tally_output w (hit_weight w r) tk,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  have rn := cd_trans w ((multiplicity_support w hr ti).mpr ni) qn
  have miss : ¬ CountDvd Q e o r d := by
    rintro ⟨g,hg,rg⟩
    have ge := (factor_two w hr.1 hg two rg).resolve_left hr.2.2.1
    have dr := am_congr w rg (am_one_right w (cd_axis w hr.1)) am_refl ge
    exact odd (cd_move w rn (am_rev dr) am_refl)
  obtain ⟨c,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨u,_,rc⟩ := cd_mul w hr.1 (rc_succ hi ie)
  obtain ⟨v,_,rj,_⟩ := rpow_total w (cd_axis w hr.1) (tally_output w (hit_weight w r) tj)
  have vw := op_grid_total w two hm nm hr miss hx xx ae rn run hi ie rc
    (all r i c u hr ni ti ie rc) dl zi rj
  exact (multiplicity_power_test w hr tk rj).mp vw

#print axioms op_cell_collect_level
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
