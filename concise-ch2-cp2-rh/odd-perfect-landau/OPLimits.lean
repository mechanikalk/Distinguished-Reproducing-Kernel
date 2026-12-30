import OPShortPowers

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

/-- An odd prime occurring once cannot supply a square in the doubled count. -/
theorem op_one_limit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (op' : ¬ CountDvd Q e o d p) (tk : CountMultiplicity Q e o p n e)
    (pp : am_mul Q e o p p x) : ¬ CountDvd Q e o x s := by
  have ts := op_double_tally w two perfect op' tk
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  intro xs
  exact read_no_back w ⟨e,count_one w,am_one_live w,two⟩
    ((multiplicity_power_test w hp ts pow).mp xs)

/-- An odd prime occurring twice cannot supply a cube in the doubled count. -/
theorem op_two_limit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (perfect : IntrinsicSum Q n n s)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (tk : CountMultiplicity Q e o p n d) (pp : am_mul Q e o p p x)
    (xp : am_mul Q e o x p y) : ¬ CountDvd Q e o y s := by
  have ts := op_double_tally w two perfect op' tk
  have square := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  have cube := rpow_succ square three (aq_comm w xp (cd_axis w hp.1))
  intro ys
  exact read_no_back w ⟨e,count_one w,am_one_live w,three⟩
    ((multiplicity_power_test w hp ts cube).mp ys)

/-- A contribution of an odd prime enters the whole sum. It cannot
    come from the doubling factor, so it divides the original count. -/
theorem op_forced_divisor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (supply : OPSupply Q e o n z p) : CountDvd Q e o p n := by
  obtain ⟨k,a,h,b,hz,tk,pow,power,pb⟩ := supply
  have ps := op_donor_return w read hz tk pow power pb
  have hn := (count_read_counts w read.2).1
  have hd := rc_succ (count_one w) two
  apply (count_euclid w hp hd hn ((ri_double w two).mpr perfect) ps).resolve_left
  rintro ⟨j,hj,pj⟩
  have je := (factor_two w hp.1 hj two pj).resolve_left hp.2.2.1
  have dp := am_congr w pj (am_one_right w (cd_axis w hp.1)) am_refl je
  exact op' (cd_move w (cd_self w hd) am_refl dp)

#print axioms op_one_limit
#print axioms op_two_limit
#print axioms op_forced_divisor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
