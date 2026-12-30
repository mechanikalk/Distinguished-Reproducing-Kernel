import OPDonorThreeBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Suppose one chain length divides another at the same prime q.
    If the shorter reading contains p, q−1 misses p and the quotient
    of readings is a power of p, the lengths must agree. -/
theorem op_donor_three_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hq : CountPrime Q e o q) (hu : rc_count Q e o u) (ue : IntrinsicSum Q u e q)
    (free : ¬ CountDvd Q e o p u)
    (shortPow : rpow_at Q e o q i r) (shortRead : DivisorRead Q e o r h t)
    (longPow : rpow_at Q e o q j s) (longRead : DivisorRead Q e o s c a)
    (il : IntrinsicSum Q i e l) (jm : IntrinsicSum Q j e m) (lm : CountDvd Q e o l m)
    (pt : CountDvd Q e o p t) (pk : rpow_at Q e o p k b) (tb : am_mul Q e o t b a) :
    SameRow Q j i := by
  obtain ⟨hr,_,ht⟩ := count_read_counts w shortRead.2
  obtain ⟨hs,_,ha⟩ := count_read_counts w longRead.2
  have nt := (divisor_prefix_live w hr shortRead.2 shortRead.1).2
  obtain ⟨n,hn,ln⟩ := lm
  have nn : ¬ SameRow Q n o := fun no =>
    roc_live w (rpow_count longPow) jm ((am_zero w ln).mpr (.inr no))
  obtain ⟨x,hx,qr⟩ := cd_mul w hq.1 hr
  obtain ⟨v,_,qs⟩ := cd_mul w hq.1 hs
  obtain ⟨y,_,ut⟩ := cd_mul w hu ht
  obtain ⟨z,_,ua⟩ := cd_mul w hu ha
  have ey := an_swap w (op_geometric w hq shortPow shortRead ue qr ut)
  have ez := an_swap w (op_geometric w hq longPow longRead ue qs ua)
  obtain ⟨v',_,xv,_⟩ := rpow_total w (cd_axis w hx) hn
  have qv := op_iterated_power w (rpow_succ shortPow il qr) xv ln
  have eq := rpow_congr w qv (rpow_succ longPow jm qs) am_refl am_refl
  have ne := op_donor_three_return w two hp odd pk ht nt pt hu free
    (aq_comm w ut (cd_axis w ht)) ey tb (rpow_move w xv am_refl am_refl eq) nn ua ez
  have ml := am_congr w ln (am_one_right w (ad_axis w ln)) am_refl ne
  exact rc_injective w jm il ml

/-- At even exponent j, a hit of three forces the base to have
    remainder one and the chain length to be divisible by three. -/
theorem op_donor_three_class (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hq : CountPrime Q e o q) (pow : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y c b) (dj : CountDvd Q e o d j)
    (jm : IntrinsicSum Q j e m) (tb : CountDvd Q e o t b) :
    CongruentCount Q e o t q e ∧ CountDvd Q e o t m := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have de : ¬ CountDvd Q e o d e := by
    rintro ⟨i,hi,di⟩
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hi di).1)
  have ot : ¬ CountDvd Q e o d t := fun dt => de (cd_diff w hd one (cd_self w hd) dt three)
  have hy := (count_read_counts w power.2).1
  obtain ⟨v,_,qy⟩ := cd_mul w hq.1 hy
  have test := op_power_hit w hq ht pow power qy jm
  obtain ⟨z,qz⟩ := (an_group w).reversible.toProbeSum.total q e
  rcases op_triple_cases w two three hq.1 qz with tq|unit|tz
  · have ve := test.1.mpr (.inr tb)
    obtain ⟨g,hg,tg⟩ := residue_dvd_transport w ht.1 ve (cd_trans w tq ⟨y,hy,qy⟩)
    exact (ht.2.2.1 (factor_one w ht.1 hg tg).1).elim
  · exact ⟨unit,(test.2 unit).mp tb⟩
  have dm := (op_minus_hit w two hq ht ot qz tz pow power jm).mp tb
  exact (de (cd_diff w hd one dj dm jm)).elim

#print axioms op_donor_three_length
#print axioms op_donor_three_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
