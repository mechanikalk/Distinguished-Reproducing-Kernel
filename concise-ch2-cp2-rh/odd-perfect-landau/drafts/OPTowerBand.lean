import OPTowerLine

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

/-- The entire geometric sum is the modulus here. Even for a
    composite sum, all earlier powers lie below it, so agreement
    with the prime z would force equality of the rows. -/
theorem op_tower_band (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (first : rpow_at Q e o q j x)
    (left : DivisorRead Q e o x h u) (je : IntrinsicSum Q j e s)
    (hz : CountPrime Q e o z) (qz : Smaller Q e o q z) (zu : Smaller Q e o z u)
    (hi : rc_count Q e o i) (is' : Smaller Q e o i s) (qi : rpow_at Q e o q i a) :
    ¬ CongruentCount Q e o u a z := by
  intro hit
  have hu := (count_read_counts w left.2).2.2
  have nj : ¬ SameRow Q j o := by
    intro jo
    have xe := (rpow_zero_iff w (cd_axis w hq.1) jo).mp first
    have ue := (divisor_read_unique w left (readings_unit w).1 xe).2
    exact read_no_back w zu (within_trans w
      (show Within Q e o u e from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ue⟩)
      (divisor_within w (count_one w) hz.2.1 ⟨z,hz.1,am_one_left⟩))
  obtain ⟨g,hg,ng,ig⟩ := is'
  obtain ⟨k,hk,kg⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨b,ik⟩ := (an_group w).reversible.toProbeSum.total i k
  have bj := rc_injective w ((rc_add_step w kg ik).mp ig) je am_refl
  have ij : Within Q e o i j := ⟨k,hk,(ag_rows w am_refl am_refl bj).mp ik⟩
  have tx := (multiplicity_power w hq first q).1 am_refl
  have ax := (multiplicity_power_test w hq tx qi).mpr ij
  have ha := op_period_power_count w hq.1 qi
  have au := op_limit_strict w ha hu (divisor_within w ha left.1 ax)
    ((op_repeated_scan w hq first left).1 nj)
  have az := residue_small_eq w hu ha hz.1 au zu hit
  rcases rc_cases hi with io|⟨m,hm,me⟩
  · exact hz.2.2.1 (am_trans (am_rev az) ((rpow_zero_iff w (cd_axis w hq.1) io).mp qi))
  obtain ⟨v,_,qm,_⟩ := rpow_total w (cd_axis w hq.1) hm
  have hv := op_period_power_count w hq.1 qm
  have qv := (rpow_step w qm me).mp qi
  have ve := (hz.2.2.2 q v hq.1 hv (am_move w qv am_refl am_refl az)).resolve_left hq.2.2.1
  have zq := am_trans (am_rev az) (am_congr w qv (am_one_right w (cd_axis w hq.1)) am_refl ve)
  exact read_no_back w qz ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr zq⟩

/-- If the sum divides a power of the odd prime r, its length is
    prime. An earlier positive return modulo r would therefore give
    a return at one, excluded by the pure reading. -/
theorem op_tower_band_unit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k y) (hq : CountPrime Q e o q)
    (first : rpow_at Q e o q j x) (left : DivisorRead Q e o x h u)
    (nj : ¬ SameRow Q j o) (uy : CountDvd Q e o u y) (je : IntrinsicSum Q j e s)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (is' : Smaller Q e o i s)
    (qi : rpow_at Q e o q i a) : ¬ CongruentCount Q e o r a e := by
  intro hit
  have hs := op_pure_length w two hr rd pow hq first left nj uy je
  have miss := fixed_small_nonmultiple w hs.1 hs.2.1 hi ni is'
  have cop := op_image_coprime w hs.1 ((count_image_prime w hs.1 hs.2.1).mp hs) miss
  have ru := op_donor_power_hit w hr pow hq first left nj uy
  obtain ⟨v,_,qx⟩ := cd_mul w hq.1 (count_read_counts w left.2).1
  have ve := (op_power_hit w hq hr first left qx je).1.mpr (.inr ru)
  exact op_pure_base w two hr rd pow hq first left nj uy
    (op_period_consecutive w hr hq.1 qi (rpow_succ first je qx) hit ve cop)

#print axioms op_tower_band
#print axioms op_tower_band_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
