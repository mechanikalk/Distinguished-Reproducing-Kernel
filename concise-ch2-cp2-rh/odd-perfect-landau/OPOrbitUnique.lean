import OPResidueExact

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


/-- Read the second exponent by the r-tally. The whole s-power
    contributes zero there. After cancelling the resulting common
    r-power, strict growth in the s-row fixes the first exponent. -/
theorem op_orbit_unique (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hs : rc_count Q e o s) (es : Smaller Q e o e s)
    (rs : ¬ CountDvd Q e o r s)
    (si : rpow_at Q e o s i u) (rj : rpow_at Q e o r j v)
    (sa : rpow_at Q e o s a x) (rb : rpow_at Q e o r b y)
    (uv : am_mul Q e o u v z) (xy : am_mul Q e o x y t) (eq : SameRow Q z t) :
    SameRow Q i a ∧ SameRow Q j b := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨m,tm⟩ := tally_exists w (hit_weight w r) hs (op_pow_positive w es)
  have mo := (hs_row_cases w m o).resolve_right fun nm =>
    rs ((multiplicity_support w hr tm).mpr nm)
  have ts := tally_move w tm am_refl mo
  have free {k h : X} (sk : rpow_at Q e o s k h) : CountMultiplicity Q e o r h o := by
    refine rpow_induct sk (fun _ d => CountMultiplicity Q e o r d o) ?_ ?_
    · exact fun _ _ _ de => tally_start de am_refl
    exact fun _ _ _ _ _ prev _ step => tally_product w ts prev step (zero o).1
  have tv := (multiplicity_power w hr rj r).1 am_refl
  have ty := (multiplicity_power w hr rb r).1 am_refl
  have tz := tally_product w (free si) tv uv (zero j).1
  have tt := tally_product w (free sa) ty xy (zero b).1
  have jb := tally_unique w (hit_weight w r) (tally_move w tz eq am_refl) tt
  have vy := rpow_congr w rj rb am_refl jb
  have vu := aq_comm w uv (rpow_axis w rj)
  have vx := am_move w (aq_comm w xy (rpow_axis w rb)) (am_rev vy) am_refl am_refl
  have ux := (am_cancel w (op_pow_live w hr.2.1 rj) vu vx).mpr eq
  refine ⟨count_bound_antisymm w ?_ ?_,jb⟩
  · exact (op_bound w (rpow_count si) (rpow_count sa)).resolve_right fun ai =>
      read_no_back w (op_pow_rise w hs es sa si ai)
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ux⟩
  exact (op_bound w (rpow_count sa) (rpow_count si)).resolve_right fun ia =>
    read_no_back w (op_pow_rise w hs es si sa ia)
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ux)⟩

#print axioms op_orbit_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
