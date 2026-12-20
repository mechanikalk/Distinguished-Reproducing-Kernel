import OPBandUnbounded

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

/-- A base in the unit class would give its length the residue
    of its reading. Only the reading can be divisible by r. -/
theorem op_pure_base (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q j y) (power : DivisorRead Q e o y c b)
    (nj : ¬ SameRow Q j o) (ba : CountDvd Q e o b a) : ¬ CongruentCount Q e o r q e := by
  intro unit
  obtain ⟨h,je⟩ := (an_group w).reversible.toProbeSum.total j e
  have rb := op_donor_power_hit w hr pow hq full power nj ba
  have bh := op_power_residue w hq full power hr.1 hr.2.1 unit je
  exact op_donor_length_free w two hr rd pow hq full power je ba (residue_dvd_transport w hr.1 bh rb)

/-- If the whole reading divides a power of an odd prime, each
    nonunit divisor of the length gives a reading hit by that prime.
    The quotient is a pure power, forcing equal lengths. -/
theorem op_pure_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q j y) (power : DivisorRead Q e o y c b)
    (nj : ¬ SameRow Q j o) (ba : CountDvd Q e o b a)
    (je : IntrinsicSum Q j e h) : CountPrime Q e o h := by
  have hj := rpow_count full
  have nh := roc_live w hj je
  have ne : ¬ SameRow Q h e := fun he => nj (rc_injective w je
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 he)
  refine ⟨rc_succ hj je,nh,ne,?_⟩
  intro i m hi hm im
  rcases hs_row_cases w i e with ie|nonunit
  · exact .inl ie
  have ni : ¬ SameRow Q i o := fun io => nh ((am_zero w im).mpr (.inl io))
  obtain ⟨l,hl,le⟩ := (rc_cases hi).resolve_left ni
  have nl : ¬ SameRow Q l o := fun lo =>
    nonunit (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hq.1) hl
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hq short q).1 am_refl)
  obtain ⟨g,u,scan,_,hu,_⟩ := divisor_read_exists w hx nx
  have ih : CountDvd Q e o i h := ⟨m,hm,im⟩
  have ub := op_length_dvd w hq short scan full power le je ih
  have ru := op_donor_power_hit w hr pow hq short scan nl (cd_trans w ub ba)
  obtain ⟨v,hv,uv⟩ := ub
  have va := cd_trans w (show CountDvd Q e o v b from ⟨u,hu,aq_comm w uv (cd_axis w hv)⟩) ba
  obtain ⟨n,rp⟩ := op_local_factor w hr pow hv va
  obtain ⟨t,ht,te⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have free : ¬ CountDvd Q e o r t := by
    rintro ⟨z,hz,rz⟩
    exact op_pure_base w two hr rd pow hq full power nj ba
      (residue_symm (residue_add_multiple w (count_one w) hr.1 hr.2.1 hz rz (an_swap w te)))
  have odd : ¬ CountDvd Q e o d r := by
    rintro ⟨z,hz,dz⟩
    exact rd (cd_move w (cd_self w hr.1) am_refl (count_prime_even w hr two hz ((ri_double w two).mp dz)))
  have jl := op_donor_three_length w two hr odd hq ht te free short scan full power le je ih ru rp uv
  have hi' := (an_group w).single ((ag_rows w jl am_refl am_refl).mp je) le
  exact .inr ((am_cancel w ni im (am_one_right w (cd_axis w hi))).mpr hi')

#print axioms op_pure_base
#print axioms op_pure_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
