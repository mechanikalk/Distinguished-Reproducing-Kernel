import OPCarryBound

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

/-- An odd first base would force 3^a ≤ q^a ≤ z ≤ 3^a.
    The second prime is larger than q and cannot equal 3^a. -/
theorem op_carry_donor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n)
    (hq : CountPrime Q e o q) (hz : CountPrime Q e o z) (hr : CountPrime Q e o r)
    (first : rpow_at Q e o q j x) (left : DivisorRead Q e o x h u)
    (ur : SameRow Q u r) (second : rpow_at Q e o z j y)
    (right : DivisorRead Q e o y i b) (ra : rpow_at Q e o r a b)
    (qz : Smaller Q e o q z) (rg : rpow_at Q e o r g p)
    (rp : IntrinsicSum Q r p c) (cm : CongruentCount Q e o z c m) :
    CountDvd Q e o m q := by
  have hn := count_prime_three w two three
  apply (cd_decide w (rc_succ (count_one w) two) hq.1).resolve_right
  intro odd
  obtain ⟨l,five⟩ := (an_group w).reversible.toProbeSum.total n m
  have nq := (op_odd_prime_gap w two three five hq odd).1
  obtain ⟨s,je⟩ := (an_group w).reversible.toProbeSum.total j e
  have hs := op_exact_length w hq first left hr ur je
  have nj : ¬ SameRow Q j o := fun jo =>
    hs.2.2.1 (am_rev ((rc_add_zero w jo).mp (an_swap w je)))
  have hb := (count_read_counts w right.2).2.2
  have rb := op_donor_power_hit w hr ra hz second right nj (cd_self w hb)
  have na : ¬ SameRow Q a o := by
    intro ao
    have be := (rpow_zero_iff w (cd_axis w hr.1) ao).mp ra
    obtain ⟨t,ht,rt⟩ := cd_move w rb am_refl be
    exact hr.2.2.1 (factor_one w hr.1 ht rt).1
  have ne := (op_repeated_return w hq hz hr first left ur second right rb qz).2
  obtain ⟨v,hv,ve⟩ := (rc_cases hb).resolve_left (divisor_prefix_live w
    (count_read_counts w right.2).1 right.2 right.1).2
  obtain ⟨d,hd,zd,_⟩ := op_sum_predecessor w hz second right nj am_refl ve
  have be := residue_symm (residue_add_multiple w (count_one w) hz.1 hz.2.1 hd zd (an_swap w ve))
  obtain ⟨t,_,qa,_⟩ := rpow_total w (cd_axis w hq.1) (rpow_count ra)
  obtain ⟨f',_,la,_⟩ := rpow_total w (cd_axis w hn.1) (rpow_count ra)
  have tz := op_repeated_size w hq hz hr first left ur second right ra qa
  have low := within_trans w (op_pow_base w hn.1 la qa nq) tz
  have high := op_carry_bound w two three hr.1 hr.2.1 hz rg rp cm na ra be la ne
  have eq := count_bound_antisymm w low high
  obtain ⟨k,hk,ke⟩ := (rc_cases (rpow_count ra)).resolve_left na
  obtain ⟨v',_,nk,_⟩ := rpow_total w (cd_axis w hn.1) hk
  have nv := am_move w ((rpow_step w nk ke).mp la) am_refl am_refl eq
  have ve' := (hz.2.2.2 n v' hn.1 (op_period_power_count w hn.1 nk) nv).resolve_left hn.2.2.1
  have zn := am_congr w nv (am_one_right w (cd_axis w hn.1)) am_refl ve'
  exact read_no_back w qz (within_trans w
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr zn⟩ nq)

#print axioms op_carry_donor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
