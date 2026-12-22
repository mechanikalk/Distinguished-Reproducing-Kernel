import OPQuintLength

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Removing the multiplier t from a multiple of a square
    preserves every prime of that square. Thus every prime
    of the pure remainder sees the same second return. -/
theorem op_quint_rule (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : CountPrime Q e o t)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (first : DivisorRead Q e o a h b) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x n) (pe : IntrinsicSum Q p e n)
    (tx : am_mul Q e o t x m) (vm : CountDvd Q e o v m)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y v)
    (hz : CountPrime Q e o z) (zv : CountDvd Q e o z v) :
    ∃ g u c, rpow_at Q e o r g u ∧ IntrinsicSum Q r u c ∧ CongruentCount Q e o z c d := by
  have zx : CountDvd Q e o z x := by
    rcases hs_row_cases w z t with zt|diff
    · obtain ⟨u,hu,zu⟩ := (count_euclid w hz hy hy yy zv).elim (fun h => h) (fun h => h)
      obtain ⟨a',_,zz⟩ := cd_mul w hz.1 hz.1
      obtain ⟨b',hb',uu⟩ := cd_mul w hu hu
      have yv : CountDvd Q e o a' v := ⟨b',hb',aq_quad w zu zu zz uu yy⟩
      exact op_unscale w hz.2.1 hz.1 zz (am_move w tx (am_rev zt) am_refl am_refl)
        (cd_trans w yv vm)
    exact (count_euclid w hz ht.1 hx tx (cd_trans w zv vm)).resolve_left
      (op_distinct_free w ht hz (fun tz => diff (am_rev tz)))
  obtain ⟨g,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨u,_,rg,_⟩ := rpow_total w (cd_axis w hr.1) (rc_succ (rpow_count pow) ke)
  obtain ⟨c,ru⟩ := (an_group w).reversible.toProbeSum.total r u
  exact ⟨g,u,c,rg,ru,op_orbit_sum w two hr pow first
    ((ag_rows w bp am_refl am_refl).mpr pe) xx hz zx ke rg ru⟩

#print axioms op_quint_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
