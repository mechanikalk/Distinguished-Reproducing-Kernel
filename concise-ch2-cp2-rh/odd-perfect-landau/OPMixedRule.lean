import OPMixedSingle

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

/-- The second return holds at every prime of the complement
    except possibly three. At a full square it holds even there. -/
theorem op_mixed_rule (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (first : DivisorRead Q e o a h b) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x n) (pe : IntrinsicSum Q p e n)
    (tx : am_mul Q e o t x m) (vm : CountDvd Q e o v m)
    (hz : CountPrime Q e o z) (zv : CountDvd Q e o z v)
    (alt : (¬ SameRow Q z t) ∨ ∃ y, am_mul Q e o z z y ∧ CountDvd Q e o y v) :
    ∃ g u c, rpow_at Q e o r g u ∧ IntrinsicSum Q r u c ∧ CongruentCount Q e o z c d := by
  have ht := count_prime_three w two three
  have zx : CountDvd Q e o z x := by
    rcases hs_row_cases w z t with zt|diff
    · obtain ⟨y,zz,yv⟩ := alt.resolve_left (fun no => no zt)
      exact op_unscale w hz.2.1 hz.1 zz (am_move w tx (am_rev zt) am_refl am_refl)
        (cd_trans w yv vm)
    exact (count_euclid w hz ht.1 hx tx (cd_trans w zv vm)).resolve_left
      (op_distinct_free w ht hz (fun tz => diff (am_rev tz)))
  obtain ⟨g,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨u,_,rg,_⟩ := rpow_total w (cd_axis w hr.1) (rc_succ (rpow_count pow) ke)
  obtain ⟨c,ru⟩ := (an_group w).reversible.toProbeSum.total r u
  exact ⟨g,u,c,rg,ru,op_orbit_sum w two hr pow first
    ((ag_rows w bp am_refl am_refl).mpr pe) xx hz zx ke rg ru⟩

/-- From q²R = 3X, q³ = 1 and X = 1 one gets R = 3q
    at the same modulus. -/
theorem op_mixed_row (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (ht : rc_count Q e o t) (hq : rc_count Q e o q)
    (hy : rc_count Q e o y) (hv : rc_count Q e o v)
    (tx : am_mul Q e o t x m) (xe : CongruentCount Q e o r x e)
    (yv : am_mul Q e o y v m) (qy : am_mul Q e o q y l)
    (le : CongruentCount Q e o r l e) (tq : am_mul Q e o t q u) :
    CongruentCount Q e o r v u := by
  obtain ⟨j,_,lv⟩ := cd_mul w (count_mul w hq hy qy) hv
  have qm := op_reassociate w qy yv lv
  have jv := residue_mul w hr.1 hr.2.1 le (residue_refl w hv hr.1 hr.2.1) lv am_one_left
  have mt := residue_mul w hr.1 hr.2.1 (residue_refl w ht hr.1 hr.2.1) xe tx
    (am_one_right w (cd_axis w ht))
  have ju := residue_mul w hr.1 hr.2.1 (residue_refl w hq hr.1 hr.2.1) mt qm
    (aq_comm w tq (cd_axis w hq))
  exact residue_trans w hr.1 (residue_symm jv) ju

#print axioms op_mixed_rule
#print axioms op_mixed_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
