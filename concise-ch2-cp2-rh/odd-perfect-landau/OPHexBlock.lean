import OPLiftBatchMotion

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

/-- Every nontrivial odd prime power in the square remainder
    reads more than three. If its odd reading divides 3A, where
    A is a power of p, the base returns at p with odd length. -/
theorem op_hex_block (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (pow : rpow_at Q e o p k a) (ta : am_mul Q e o t a n)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q j y) (nj : ¬ SameRow Q j o)
    (scan : DivisorRead Q e o y h b) (ob : ¬ CountDvd Q e o d b)
    (bn : CountDvd Q e o b n) : OPFreePeriod Q e o d p q := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  obtain ⟨hy,_,hb⟩ := count_read_counts w scan.2
  obtain ⟨f',five⟩ := (an_group w).reversible.toProbeSum.total t d
  have tq := (op_odd_prime_gap w two three five hq oq).1
  have qy := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
  have pb : CountDvd Q e o p b := by
    refine (cd_decide w hp.1 hb).resolve_right ?_
    intro miss
    have at' := aq_comm w ta (cd_axis w (op_period_power_count w hp.1 pow))
    have bt := (op_base_hits w hp pow ht.1 pt at' hb).mp ⟨bn,miss⟩
    exact read_no_back w ((op_repeated_scan w hq full scan).1 nj)
      (within_trans w (divisor_within w hb ht.2.1 bt)
        (within_trans w tq (divisor_within w hq.1 scan.1 qy)))
  have dj := (cd_decide w hd (rpow_count full)).resolve_right
    (fun miss => ob ((op_power_parity w two hq oq full scan).mpr miss))
  obtain ⟨l,je⟩ := (an_group w).reversible.toProbeSum.total j e
  have dl : ¬ CountDvd Q e o d l := by
    intro hit
    obtain ⟨x,hx,dx⟩ := cd_diff w hd one dj hit je
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hx dx).1)
  obtain ⟨z,_,prod⟩ := cd_mul w hq.1 hy
  exact ⟨l,z,dl,rpow_succ full je prod,(op_power_hit w hq hp full scan prod je).1.mpr (.inr pb)⟩

#print axioms op_hex_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
