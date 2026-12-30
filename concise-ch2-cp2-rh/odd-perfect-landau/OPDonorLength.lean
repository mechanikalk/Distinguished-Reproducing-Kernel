import OPPureDivisor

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

/-- A positive power reading dividing a pure power of r must
    contain r. Otherwise the reading divides the unit, although
    the prime base is at most the reading. -/
theorem op_donor_power_hit (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (scan : DivisorRead Q e o y h b) (nj : ¬ SameRow Q j o)
    (ba : CountDvd Q e o b a) : CountDvd Q e o r b := by
  have hb := (count_read_counts w scan.2).2.2
  apply (cd_decide w hr.1 hb).resolve_right
  intro miss
  have be := cd_move w (cd_self w hb) am_refl (op_pure_unit w hr pow hb ba miss)
  have qy := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
  obtain ⟨x,hx,xe⟩ := (rc_cases hq.1).resolve_left hq.2.1
  exact hq.2.2.1 (count_bound_antisymm w (within_trans w (divisor_within w hq.1 scan.1 qy)
    (within_trans w (op_sum_bound w scan) (divisor_within w hb (am_one_live w) be)))
    ⟨x,hx,an_swap w xe⟩)

/-- If r divides the length, the shorter block of length r
    forces q^r to return to one. The prime return gives q in
    the same comparison, excluding a pure power reading. -/
theorem op_donor_length_free (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (rd : ¬ CountDvd Q e o r d) (pow : rpow_at Q e o r k a)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (scan : DivisorRead Q e o y h b) (jn : IntrinsicSum Q j e n)
    (ba : CountDvd Q e o b a) : ¬ CountDvd Q e o r n := by
  intro rn
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hq.1) hl
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hq short q).1 am_refl)
  obtain ⟨i,s,read,_⟩ := divisor_read_exists w hx nx
  have sa := cd_trans w (op_length_dvd w hq short read full scan le jn rn) ba
  have rs := op_donor_power_hit w hr pow hq short read nl sa
  obtain ⟨z,_,qx⟩ := cd_mul w hq.1 hx
  have ze := (op_power_hit w hq hr short read qx le).1.mpr (.inr rs)
  have free : ¬ CountDvd Q e o r q := by
    intro rq
    obtain ⟨u,hu,ru⟩ := residue_dvd_transport w hr.1 ze (cd_trans w rq ⟨x,hx,qx⟩)
    exact hr.2.2.1 (factor_one w hr.1 hu ru).1
  have xe := op_prime_return w hr le hq.1 free short
  have zq := residue_mul_right w hr.1 hr.2.1 xe hq.1 (aq_comm w qx (cd_axis w hx)) am_one_left
  have unit := residue_trans w hr.1 (residue_symm zq) ze
  exact op_donor_unit_miss w two hl le hr rd pow hq full scan jn unit rn ba

#print axioms op_donor_power_hit
#print axioms op_donor_length_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
