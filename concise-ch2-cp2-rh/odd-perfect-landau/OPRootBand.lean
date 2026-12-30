import OPRepeatedSize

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

/-- Before the length, each power divides the final power.
    The divisor sum exceeds the final power since it misses q. -/
theorem op_root_band_below (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y h b) (hr : CountPrime Q e o r)
    (br : SameRow Q b r) (je : IntrinsicSum Q j e s)
    (is' : Smaller Q e o i s) (qi : rpow_at Q e o q i v) :
    Smaller Q e o v r := by
  obtain ⟨g,hg,ng,ig⟩ := is'
  obtain ⟨k,hk,kg⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨a,ik⟩ := (an_group w).reversible.toProbeSum.total i k
  have aj := rc_injective w ((rc_add_step w kg ik).mp ig) je am_refl
  have ij : Within Q e o i j := ⟨k,hk,(ag_rows w am_refl am_refl aj).mp ik⟩
  have ty := (multiplicity_power w hq full q).1 am_refl
  have vy := (multiplicity_power_test w hq ty qi).mpr ij
  have hv := op_period_power_count w hq.1 qi
  have hy := (count_read_counts w power.2).1
  have hs := op_exact_length w hq full power hr br je
  have nj : ¬ SameRow Q j o := fun jo =>
    hs.2.2.1 (am_rev ((rc_add_zero w jo).mp (an_swap w je)))
  have free : ¬ CountDvd Q e o q e := by
    rintro ⟨x,hx,qx⟩
    exact hq.2.2.1 (factor_one w hq.1 hx qx).1
  have qb := (op_chain_product w hq full free (am_one_right w (cd_axis w hy))
    power (readings_unit w).1 power).1
  apply (op_bound w hr.1 hv).resolve_left
  intro rv
  have by' := within_trans w (show Within Q e o b r from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr br⟩)
    (within_trans w rv (divisor_within w hv power.1 vy))
  exact qb (cd_move w ((multiplicity_support w hq ty).mpr nj) am_refl
    (count_bound_antisymm w (op_sum_bound w power) by'))

/-- A prime strictly between the base and the reading cannot
    agree with any of these powers modulo the reading. -/
theorem op_root_band (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y h b) (hr : CountPrime Q e o r)
    (br : SameRow Q b r) (je : IntrinsicSum Q j e s)
    (hz : CountPrime Q e o z) (qz : Smaller Q e o q z) (zr : Smaller Q e o z r)
    (hi : rc_count Q e o i) (is' : Smaller Q e o i s) (qi : rpow_at Q e o q i v) :
    ¬ CongruentCount Q e o r v z := by
  intro hit
  have vr := op_root_band_below w hq full power hr br je is' qi
  have vz := residue_small_eq w hr.1 (op_period_power_count w hq.1 qi) hz.1 vr zr hit
  rcases rc_cases hi with io|⟨k,hk,ke⟩
  · exact hz.2.2.1 (am_trans (am_rev vz) ((rpow_zero_iff w (cd_axis w hq.1) io).mp qi))
  obtain ⟨u,_,qk,_⟩ := rpow_total w (cd_axis w hq.1) hk
  have hu := op_period_power_count w hq.1 qk
  have qu := (rpow_step w qk ke).mp qi
  have ue := (hz.2.2.2 q u hq.1 hu (am_move w qu am_refl am_refl vz)).resolve_left hq.2.2.1
  have zq := am_trans (am_rev vz) (am_congr w qu (am_one_right w (cd_axis w hq.1)) am_refl ue)
  exact read_no_back w qz ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr zq⟩

/-- At a positive index the power contains q, so it cannot
    return to the unit before the full length. -/
theorem op_root_band_unit (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y h b) (hr : CountPrime Q e o r)
    (br : SameRow Q b r) (je : IntrinsicSum Q j e s)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (is' : Smaller Q e o i s) (qi : rpow_at Q e o q i v) :
    ¬ CongruentCount Q e o r v e := by
  intro hit
  obtain ⟨d,hd,de⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have nd : ¬ SameRow Q d o := fun h =>
    hr.2.2.1 (am_rev ((rc_add_zero w h).mp (an_swap w de)))
  have vr := op_root_band_below w hq full power hr br je is' qi
  have ve := residue_small_eq w hr.1 (op_period_power_count w hq.1 qi) (count_one w)
    vr ⟨d,hd,nd,an_swap w de⟩ hit
  obtain ⟨k,hk,ke⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨u,_,qk,_⟩ := rpow_total w (cd_axis w hq.1) hk
  have qu := am_move w ((rpow_step w qk ke).mp qi) am_refl am_refl ve
  exact hq.2.2.1 (factor_one w hq.1 (op_period_power_count w hq.1 qk) qu).1

#print axioms op_root_band_below
#print axioms op_root_band
#print axioms op_root_band_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
