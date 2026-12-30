import OPQuinLimit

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

/-- A successor of an even count is odd. -/
theorem op_oct_successor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dk : CountDvd Q e o d k)
    (ke : IntrinsicSum Q k e l) : ¬ CountDvd Q e o d l := by
  intro dl
  have one := count_one w
  have hd := rc_succ one two
  obtain ⟨x,hx,dx⟩ := cd_diff w hd one dk dl ke
  exact am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hx dx).1)

/-- Nine divides m while p misses m. Its odd factor B is the
    reading at p^k, so k is even and the return length is odd. -/
theorem op_oct_start {N L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (tt : am_mul Q e o t t N) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (om : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o p m)
    (nb : am_mul Q e o N b m) (ke : IntrinsicSum Q k e L) :
    (¬ SameRow Q p t) ∧ CountDvd Q e o d k ∧ (¬ CountDvd Q e o d L) := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hb := (count_read_counts w first.2).2.2
  have tm := cd_trans w (show CountDvd Q e o t N from ⟨t,ht,tt⟩) ⟨b,hb,nb⟩
  have bm : CountDvd Q e o b m := ⟨N,count_mul w ht ht tt,aq_comm w nb (cd_axis w hb)⟩
  have dk := (cd_decide w hd (rpow_count pow)).resolve_right fun miss =>
    om (cd_trans w ((op_power_parity w two hp odd pow first).mpr miss) bm)
  exact ⟨fun pt => free (cd_move w tm (am_rev pt) am_refl),dk,op_oct_successor w two dk ke⟩

/-- The square of an odd prime is at least nine. An odd reading
    of a nonunit power exceeds that square, so a reading dividing
    9A has to contain p. This supplies the odd return at p. -/
theorem op_oct_block {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (hp : CountPrime Q e o p) (pn : ¬ CountDvd Q e o p N)
    (pow : rpow_at Q e o p k a) (na : am_mul Q e o N a n)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q j y) (nj : ¬ SameRow Q j o)
    (scan : DivisorRead Q e o y h b) (ob : ¬ CountDvd Q e o d b)
    (bn : CountDvd Q e o b n) : OPFreePeriod Q e o d p q := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  obtain ⟨hy,_,hb⟩ := count_read_counts w scan.2
  have dj := (cd_decide w hd (rpow_count full)).resolve_right
    (fun miss => ob ((op_power_parity w two hq oq full scan).mpr miss))
  have pb : CountDvd Q e o p b := by
    refine (cd_decide w hp.1 hb).resolve_right ?_
    intro miss
    have an := aq_comm w na (cd_axis w (op_period_power_count w hp.1 pow))
    have bN := (op_base_hits w hp pow (count_mul w ht.1 ht.1 tt) pn an hb).mp ⟨bn,miss⟩
    have tq := (op_odd_prime_gap w two three (az_rotate w four two five) hq oq).1
    have tj := (multiplicity_power w hq full q).1 am_refl
    have qy := (multiplicity_support w hq tj).mpr nj
    obtain ⟨u,qq,uy⟩ := (op_even_power w two three four hq qy tj dj).1
    have ny := within_trans w (op_mul_limits w hq.1 ht.1 tq tq tt qq)
      (divisor_within w (count_mul w hq.1 hq.1 qq) scan.1 uy)
    exact read_no_back w ((op_repeated_scan w hq full scan).1 nj)
      (within_trans w (divisor_within w hb (aq_live w tt ht.2.1 ht.2.1) bN) ny)
  obtain ⟨i,je⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨z,_,prod⟩ := cd_mul w hq.1 hy
  exact ⟨i,z,op_oct_successor w two dj je,rpow_succ full je prod,
    (op_power_hit w hq hp full scan prod je).1.mpr (.inr pb)⟩

#print axioms op_oct_successor
#print axioms op_oct_start
#print axioms op_oct_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
