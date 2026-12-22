import OPPrimeScaleOrder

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

/-- For an odd prime multiplier the first reading has exactly
    one factor of two. Thus four divides the positive predecessor
    of p. The earlier multiplier comparison also applies to S. -/
theorem op_prime_scale_floor {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hS : CountPrime Q e o S) (sd : ¬ CountDvd Q e o S d) (ds : ¬ CountDvd Q e o d S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) (sa : am_mul Q e o S a u) :
    Within Q e o F p ∧ Within Q e o F S := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  obtain ⟨_,_,op',om,_,h,b,z,first,sb,mm⟩ :=
    op_prime_multiplier w two hS sd ds read odd perfect hp pow base am free sa
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  have dm := (ri_double w two).mpr mm
  have db := op_peel w hS hb sb hd sd ⟨m,(count_read_counts w base.2).1,dm⟩
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w nd hd (op_four w two three four) dm
      (cd_trans w lb ⟨S,hS.1,aq_comm w sb (cd_axis w hb)⟩))
  have pl := (op_both_classes w two three four hp op' pow first db miss).1
  obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ni : ¬ SameRow Q i o := fun io => hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  have li := residue_gap_dvd w hl hi (an_swap w ie) (residue_symm pl)
  have fp := (op_shift w (an_swap w five) (an_swap w ie)).mpr (divisor_within w hl ni li)
  exact ⟨fp,(op_multiplier_five w two three four five read odd perfect hp pow base am free
    hS.1 (aq_comm w sa (cd_axis w ha))).1⟩

#print axioms op_prime_scale_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
