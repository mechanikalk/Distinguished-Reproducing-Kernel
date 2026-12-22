import OPPowBase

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

/-- With a base above the unit, increasing the exponent contributes
    a new factor at least as large as the base. -/
theorem op_pow_rise (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (big : Smaller Q e o e a)
    (ix : rpow_at Q e o a i x) (jy : rpow_at Q e o a j y)
    (ij : Smaller Q e o i j) : Smaller Q e o x y := by
  obtain ⟨d,hd,nd,id'⟩ := ij
  obtain ⟨k,hk,ke⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨s,_,ak,_⟩ := rpow_total w (cd_axis w ha) hk
  obtain ⟨u,_,ad,_⟩ := rpow_total w (cd_axis w ha) hd
  have na := op_pow_positive w big
  have au := divisor_within w ha (op_pow_live w na ad)
    ⟨s,op_period_power_count w ha ak,(rpow_step w ak ke).mp ad⟩
  have eu := (op_bound w (op_period_power_count w ha ad) (count_one w)).resolve_left
    (fun ue => read_no_back w big (within_trans w au ue))
  have hx := op_period_power_count w ha ix
  exact op_growth_three_scale w hx (op_pow_live w na ix) eu
    (am_one_right w (cd_axis w hx)) ((rpow_add_iff w ix ad id').mp jy)

/-- Each exponent step gains at least one count in the power. -/
theorem op_pow_covers (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (big : Smaller Q e o e a)
    (ix : rpow_at Q e o a i x) : Within Q e o i x := by
  refine rpow_induct ix (fun j y => Within Q e o j y) ?_ ?_
  · intro j y jo ye
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact ⟨e,count_one w,(ag_rows w jo am_refl ye).mpr oe⟩
  intro j k y z jy prev jk ay
  obtain ⟨d,hd,nd,yd⟩ := op_pow_advance w ha big jy ay
  obtain ⟨s,hs,se⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨u,ye⟩ := (an_group w).reversible.toProbeSum.total y e
  have ku := (op_shift w (an_swap w jk) (an_swap w ye)).mpr prev
  exact within_trans w ku ⟨s,hs,bezout_translate w (an_swap w se) ye yd⟩

#print axioms op_pow_rise
#print axioms op_pow_covers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
