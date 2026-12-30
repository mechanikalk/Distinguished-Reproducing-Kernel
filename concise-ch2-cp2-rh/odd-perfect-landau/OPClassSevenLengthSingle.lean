import OPClassSevenMiss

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

/-- When the reading at nine divides the complementary reading,
    its prime lies in the unit class at three and exceeds seven.
    It misses every factor of the multiplier, so it must equal p. -/
theorem op_class_seven_single {S I U V N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (ts : am_mul Q e o t S I) (iu : am_mul Q e o I U V) (hu : rc_count Q e o U)
    (avoid : ∀ r, CountPrime Q e o r → CountDvd Q e o r U → ¬ CongruentCount Q e o t r e)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (sa : am_mul Q e o V a v) (tt : am_mul Q e o t t N)
    (scan : DivisorRead Q e o N c r) (rv : CountDvd Q e o r v)
    (pe' : IntrinsicSum Q p e x) : CountDvd Q e o S x := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  obtain ⟨i,six⟩ := plus t t
  obtain ⟨j,twelve⟩ := plus i i
  obtain ⟨q,thirteen⟩ := plus j e
  obtain ⟨u,ten⟩ := plus S t
  obtain ⟨g,_,sixty⟩ := cd_mul w (count_add w ht.1 ht.1 six) (count_add w hs.1 ht.1 ten)
  obtain ⟨b,step⟩ := plus g e
  obtain ⟨tj,values⟩ := op_row_steps w two three four seven six twelve thirteen ten sixty step
  obtain ⟨hq,_,_,qe,_,sq,_⟩ :=
    op_low_values w two three four seven six twelve thirteen ten sixty step tj values
  have square := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  obtain ⟨l',n,tl,tn,ne⟩ := op_square_terms w two ht square scan am_refl
  have jn := am_congr w tj tn am_refl ((an_group w).single four tl)
  have qr := (an_group w).single ((ag_rows w jn am_refl am_refl).mp thirteen) ne
  have qv := cd_move w rv (am_rev qr) am_refl
  have hi := count_mul w ht.1 hs.1 ts
  have hv := count_mul w hi hu iu
  have miss : ¬ CountDvd Q e o q V := by
    intro hit
    have qi := (count_euclid w hq hi hu iu hit).resolve_right (fun qu => avoid q hq qu qe)
    have qt := op_distinct_free w ht hq (op_class_exclusions w two three hq qe).2
    exact fixed_small_nonmultiple w hq.1 hq.2.1 hs.1 hs.2.1 sq
      ((count_euclid w hq ht.1 hs.1 ts qi).resolve_left qt)
  have qa := (count_euclid w hq hv (op_period_power_count w hp.1 pow) sa qv).resolve_left miss
  have pq := (hs_row_cases w p q).resolve_right fun diff =>
    (multiplicity_support w hq ((multiplicity_power w hp pow q).2 diff)).mp qa am_refl
  exact op_class_seven_thirteen w two three four seven tt scan
    ((ag_rows w (am_trans pq qr) am_refl am_refl).mp pe')

#print axioms op_class_seven_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
