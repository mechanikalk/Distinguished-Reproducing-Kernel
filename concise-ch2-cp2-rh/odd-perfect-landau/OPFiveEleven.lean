import OPFiveElevenRead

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

/-- When five divides the length at five, the shorter reading
    contributes eleven to the complete sum. The class of p modulo
    four forces eleven into the multiplier. -/
theorem op_five_eleven_length {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m c u)
    (hv : rc_count Q e o v) (va : am_mul Q e o v a u)
    (tally : CountMultiplicity Q e o F m h) (le : IntrinsicSum Q h e L)
    (fl : CountDvd Q e o F L) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨S,seven⟩ := plus t l
  obtain ⟨I,eleven⟩ := plus S l
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  have hf := op_five_prime w two three four five
  obtain ⟨g,_,fourth,_⟩ := rpow_total w (cd_axis w hf.1) hl
  obtain ⟨b,q,scan,_⟩ := divisor_read_exists w (op_period_power_count w hf.1 fourth)
    (op_pow_live w hf.2.1 fourth)
  obtain ⟨hi,iq,ie⟩ := op_five_eleven_read w two three four five seven eleven fourth scan
  obtain ⟨x,full,_⟩ := (multiplicity_greatest w hf tally).1
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hf full F).1 am_refl)
  obtain ⟨j,z,read,_⟩ := divisor_read_exists w hx nx
  have qu := op_donor_return w base hf tally full read
    (op_length_dvd w hf fourth scan full read five le fl)
  have pi := op_class_eleven_distinct w two three four seven eleven hp pl
  have miss := (multiplicity_power w hp pow I).2 pi
  refine ⟨I,hi,?_,ie⟩
  exact (count_euclid w hi hv (op_period_power_count w hp.1 pow) va (cd_trans w iq qu)).resolve_right
    (fun ia => (multiplicity_support w hi miss).mp ia am_refl)

#print axioms op_five_eleven_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
