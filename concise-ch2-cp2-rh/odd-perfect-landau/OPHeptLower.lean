import OPHeptReturn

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

/-- For a mixed square with r at least the multiplier t, a base
    below t would bound its reading by t² and force r = t. -/
theorem op_hept_square_lower (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : CountPrime Q e o t)
    (hr : CountPrime Q e o r) (tr : Within Q e o t r) (rt : ¬ SameRow Q r t)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q d y)
    (scan : DivisorRead Q e o y i z) (hb : rc_count Q e o b)
    (fb : am_mul Q e o t b z) (rz : CountDvd Q e o r z) : Within Q e o t q := by
  refine (op_bound w ht.1 hq.1).resolve_right ?_
  intro qt
  obtain ⟨p,_,tt⟩ := cd_mul w ht.1 ht.1
  have high := (op_repeated_scan w hq full scan).2 t p ht.1 qt
    (rpow_succ (rpow_one w (cd_axis w ht.1)) two tt)
  have bt := op_limit_cancel w ht.1 ht.2.1 hb ht.1 fb tt high
  have rb := (count_euclid w hr ht.1 hb fb rz).resolve_left
    (op_distinct_free w ht hr (fun h => rt (am_rev h)))
  have nz := (divisor_prefix_live w (count_read_counts w scan.2).1 scan.2 scan.1).2
  have nb : ¬ SameRow Q b o := fun bo => nz ((am_zero w fb).mpr (.inr bo))
  exact rt (count_bound_antisymm w (within_trans w (divisor_within w hr.1 nb rb) bt) tr)

/-- At length t, the power and its successor both return at t.
    Thus the predecessor of q is a positive multiple of t. -/
theorem op_hept_power_lower (w : rw_marked Q e o f M D P)
    (ht : CountPrime Q e o t) (le : IntrinsicSum Q l e t)
    (hq : CountPrime Q e o q) (qt : ¬ SameRow Q q t) (full : rpow_at Q e o q l y)
    (scan : DivisorRead Q e o y i z) (tz : CountDvd Q e o t z) : Within Q e o t q := by
  have ye := op_prime_return w ht le hq.1 (op_distinct_free w hq ht qt) full
  obtain ⟨u,_,qy⟩ := cd_mul w hq.1 (op_period_power_count w hq.1 full)
  have ue := (op_power_hit w hq ht full scan qy le).1.mpr (.inr tz)
  have uq := residue_mul w ht.1 ht.2.1 (residue_refl w hq.1 ht.1 ht.2.1) ye qy
    (am_one_right w (cd_axis w hq.1))
  have qe := residue_trans w ht.1 (residue_symm uq) ue
  obtain ⟨h,hh,he⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have nh : ¬ SameRow Q h o := fun ho =>
    hq.2.2.1 (am_rev ((rc_add_zero w ho).mp (an_swap w he)))
  have th := divisor_within w ht.1 nh (residue_gap_dvd w ht.1 hh (an_swap w he) (residue_symm qe))
  exact within_trans w th ⟨e,count_one w,he⟩

#print axioms op_hept_square_lower
#print axioms op_hept_power_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
