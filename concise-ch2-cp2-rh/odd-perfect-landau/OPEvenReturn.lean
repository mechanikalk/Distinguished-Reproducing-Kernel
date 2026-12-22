import OPCarryDonor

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

/-- At even exponent the preceding scan has even length.
    Its initial two-term sum divides the excess over the unit. -/
theorem op_even_return (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (bp : SameRow Q b p) (dk : CountDvd Q e o d k) (re : IntrinsicSum Q r e t) :
    ∃ v, rc_count Q e o v ∧ IntrinsicSum Q e v p ∧ CountDvd Q e o t v := by
  have unit := (readings_unit w).1
  rcases rc_cases (rpow_count pow) with ko|⟨i,hi,ie⟩
  · have ae := rpow_congr w pow (rpow_zero (cd_axis w hr.1)) am_refl ko
    have be := (divisor_read_unique w first unit ae).2
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans (am_rev be) bp),
      cd_zero w (rc_succ hr.1 re) am_refl⟩
  obtain ⟨x,_,ri,_⟩ := rpow_total w (cd_axis w hr.1) hi
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hr ri r).1 am_refl)
  obtain ⟨c,u,prev,_,hu,_⟩ := divisor_read_exists w hx nx
  obtain ⟨j,s,prime,_⟩ := divisor_read_exists w hr.1 hr.2.1
  have su := op_length_dvd w hr (rpow_one w (cd_axis w hr.1)) prime ri prev two ie dk
  have tu := cd_move w su ((an_group w).single (divisor_prime w hr prime).2 re) am_refl
  have free : ¬ CountDvd Q e o r e := by
    rintro ⟨z,hz,rz⟩
    exact hr.2.2.1 (factor_one w hr.1 hz rz).1
  have ae := am_one_right w (cd_axis w (count_read_counts w first.2).1)
  obtain ⟨v,ru,ve⟩ := op_recurrence w hr pow free ae ((rpow_step w ri ie).mp pow)
    unit prev first
  exact ⟨v,count_mul w hr.1 hu ru,(ag_rows w am_refl am_refl bp).mp (an_swap w ve),
    cd_trans w tu ⟨r,hr.1,aq_comm w ru (cd_axis w hu)⟩⟩

#print axioms op_even_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
