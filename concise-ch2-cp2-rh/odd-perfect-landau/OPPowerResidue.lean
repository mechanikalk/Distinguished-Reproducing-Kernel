import OPDichotomy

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

/-- When the prime and the unit have the same remainder, the measured
    divisor sum advances by one class at every step of the power. -/
theorem op_power_residue (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (read : DivisorRead Q e o a c s)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (pe : CongruentCount Q e o d p e) (ke : IntrinsicSum Q k e j) :
    CongruentCount Q e o d s j := by
  have unit := (readings_unit w).1
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  refine rpow_induct pow (fun k a => ∀ c s j, DivisorRead Q e o a c s →
    IntrinsicSum Q k e j → CongruentCount Q e o d s j) ?_ ?_ c s j read ke
  · intro _ _ ko ae _ _ _ first kj
    have se := (divisor_read_unique w first unit ae).2
    have ej := (rc_add_zero w ko).mp (an_swap w kj)
    exact residue_of_row w hd nd (count_read_counts w first.2).2.2 (am_trans se ej)
  intro k l x y px ih kl py _ _ j last lj
  have hx := (tally_input w ((multiplicity_power w hp px p).1 am_refl)).1
  have nx : ¬ SameRow Q x o := fun xo => last.1 ((am_zero w py).mpr (.inr xo))
  obtain ⟨b,u,prev,_,_,_⟩ := divisor_read_exists w hx nx
  have ye := am_one_right w (cd_axis w (count_read_counts w last.2).1)
  obtain ⟨r,pu,re⟩ := op_recurrence w hp (rpow_succ px kl py) free ye py unit prev last
  have rl := residue_mul w hd nd pe (ih b u l prev kl) pu am_one_left
  exact residue_add_right w hd nd rl (count_one w) re lj

/-- At an odd prime the sum of divisors is even exactly when the
    exponent is odd, including the unit power at exponent zero. -/
theorem op_power_parity (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (read : DivisorRead Q e o a c s) :
    CountDvd Q e o d s ↔ ¬ CountDvd Q e o d k := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have sj := op_power_residue w hp pow read hd nd (op_odd w two hp.1 odd) ke
  constructor
  · intro ds dk
    obtain ⟨v,hv,dv⟩ := cd_diff w hd (count_one w) dk (residue_dvd_transport w hd sj ds) ke
    have de := (factor_one w hd hv dv).1
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de)
  intro ok
  have jd := residue_add_right w hd nd (op_odd w two (rpow_count pow) ok) (count_one w) ke two
  exact residue_dvd_transport w hd (residue_symm (residue_trans w hd sj jd)) (cd_self w hd)

#print axioms op_power_residue
#print axioms op_power_parity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
