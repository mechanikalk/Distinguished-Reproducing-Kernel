import OPOrbitUnitBound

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


/-- A full power Y=q^j whose sum is exactly r and which divides
    the half reading of r^k has exponent at most k. -/
theorem op_orbit_unit_length {A Y : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A i p)
    (pe : IntrinsicSum Q p e n) (zz : IntrinsicSum Q z z n)
    (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y l b)
    (eq : SameRow Q b r) (yz : CountDvd Q e o Y z) : Within Q e o j k := by
  rcases hs_row_cases w j o with jo|nj
  · exact ⟨k,rpow_count pow,(ag_rows w jo am_refl am_refl).mpr
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).1⟩
  have one := count_one w
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ae := rpow_congr w pow (rpow_zero (cd_axis w hr.1)) am_refl ko
    have unit := (divisor_read_unique w first (readings_unit w).1 ae).2
    have nd := (an_group w).single ((ag_rows w unit am_refl am_refl).mp pe) two
    have ze := (am_cancel w (roc_live w one two) ((ri_double w two).mpr zz)
      (am_one_right w (cd_axis w (rc_succ one two)))).mpr nd
    have qy := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
    obtain ⟨u,hu,qu⟩ := cd_move w (cd_trans w qy yz) am_refl ze
    exact hq.2.2.1 (factor_one w hq.1 hu qu).1
  obtain ⟨U,_,qy⟩ := cd_mul w hq.1 (count_read_counts w scan.2).1
  obtain ⟨h,x,v,t,hh,he,xr,xe,xa,ht,vt⟩ :=
    op_orbit_unit_step w two hr hq pow first pe zz full scan eq yz nj qy
  obtain ⟨H,_,hk,_⟩ := rpow_total w (cd_axis w hh) (rpow_count pow)
  obtain ⟨s,_,th⟩ := cd_mul w (count_add w hh hq.1 ht) (op_period_power_count w hh hk)
  obtain ⟨u,se⟩ := (an_group w).reversible.toProbeSum.total s e
  have bound := op_orbit_unit_sign w hr.1 hq hh pow xr xe xa ht vt hk th se
  exact op_orbit_unit_bound w two hq full qy hh he ht nk hk th se bound

#print axioms op_orbit_unit_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
