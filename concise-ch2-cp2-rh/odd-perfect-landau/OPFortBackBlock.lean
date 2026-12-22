import OPChorusReturn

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

/-- An odd reading of a positive odd prime power is above nine.
    If this reading divides S times a power of p with S at most
    nine, the reading must contain p. This gives an odd return. -/
theorem op_fort_back_block {F S N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (hS : CountPrime Q e o S) (sn : Within Q e o S N)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p S)
    (pow : rpow_at Q e o p k a) (ta : am_mul Q e o S a n)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q j y) (nj : ¬ SameRow Q j o)
    (scan : DivisorRead Q e o y h b) (ob : ¬ CountDvd Q e o d b)
    (bn : CountDvd Q e o b n) : OPFreePeriod Q e o d p q := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  obtain ⟨hy,_,hb⟩ := count_read_counts w scan.2
  have dj := (cd_decide w hd (rpow_count full)).resolve_right
    (fun miss => ob ((op_power_parity w two hq oq full scan).mpr miss))
  have pb : CountDvd Q e o p b := by
    refine (cd_decide w hp.1 hb).resolve_right ?_
    intro miss
    have at' := aq_comm w ta (cd_axis w (op_period_power_count w hp.1 pow))
    have bf := (op_base_hits w hp pow hS.1 pt at' hb).mp ⟨bn,miss⟩
    have tq := (op_odd_prime_gap w two three (az_rotate w four two five) hq oq).1
    have tj := (multiplicity_power w hq full q).1 am_refl
    have qy := (multiplicity_support w hq tj).mpr nj
    obtain ⟨u,qq,uy⟩ := (op_even_power w two three four hq qy tj dj).1
    have ny := within_trans w (op_mul_limits w hq.1 ht tq tq tt qq)
      (divisor_within w (count_mul w hq.1 hq.1 qq) scan.1 uy)
    exact read_no_back w ((op_repeated_scan w hq full scan).1 nj)
      (within_trans w (divisor_within w hb hS.2.1 bf) (within_trans w sn ny))
  obtain ⟨i,je⟩ := (an_group w).reversible.toProbeSum.total j e
  have ni : ¬ CountDvd Q e o d i := by
    intro hit
    obtain ⟨x,hx,dx⟩ := cd_diff w hd one dj hit je
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hx dx).1)
  obtain ⟨z,_,prod⟩ := cd_mul w hq.1 hy
  exact ⟨i,z,ni,rpow_succ full je prod,(op_power_hit w hq hp full scan prod je).1.mpr (.inr pb)⟩

#print axioms op_fort_back_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
