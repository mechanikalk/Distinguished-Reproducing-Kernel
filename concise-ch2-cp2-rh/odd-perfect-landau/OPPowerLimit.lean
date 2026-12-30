import OPPureScan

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

/-- A full power is strictly below its complementary factor.
    With positive exponent the smaller scan is a proper multiple
    of the power, and is strictly below twice the complement. -/
theorem op_power_limit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (hm : rc_count Q e o m)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) :
    Smaller Q e o a m := by
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  have ta := (multiplicity_power w hp pow p).1 am_refl
  have ha := (tally_input w ta).1
  obtain ⟨j,u,base,_,hu,_⟩ := divisor_read_exists w hm nm
  have different := op_not_equal_power w two three four read odd perfect hp pow base am free
  apply (op_bound w hm ha).resolve_left
  intro ma
  rcases hs_row_cases w k o with ko|nk
  · have ae := rpow_congr w pow (rpow_zero (cd_axis w hp.1)) am_refl ko
    obtain ⟨z,hz,mz⟩ := ma
    have me := (count_partition w hm hz ((ag_rows w am_refl am_refl ae).mp mz)).resolve_left
      (fun h => nm h.1)
    exact different (am_trans (divisor_read_unique w base (readings_unit w).1 me.1).2 (am_rev ae))
  have pa := (multiplicity_support w hp ta).mpr nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,mm⟩ := plus m m
  obtain ⟨r,aa⟩ := plus a a
  have miss := ((op_missing_double w two hp pow hm mm am pa free).mp odd).2
  obtain ⟨v,g,x,gcd,av,hg,ug,pg,xv⟩ :=
    (op_completion w hp pow base am read mm miss).mp perfect
  have ng := op_reduced_gap w hp pa miss gcd.1 av ug pg xv
  have ru := op_twice w ha (divisor_prefix_live w hm base.2 base.1).2 ⟨v,gcd.1,av⟩ different aa
  have zr := op_within_mul w (rc_succ (count_one w) two) ma
    ((ri_double w two).mpr mm) ((ri_double w two).mpr aa)
  exact read_no_back w (show Smaller Q e o u z from ⟨g,hg,ng,ug⟩) (within_trans w zr ru)

/-- The gcd in the reconstruction is nontrivial at every removed
    full power. In the exceptional case it already divides m. -/
theorem op_common_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CountDvd Q e o q u := by
  have hm := (count_read_counts w base.2).1
  have nv : ¬ SameRow Q v o := fun vo =>
    (divisor_prefix_live w hm base.2 base.1).2 ((am_zero w av).mpr (.inr vo))
  have ve : ¬ SameRow Q v e := fun eq => op_not_equal_power w two three four read odd perfect
    hp pow base am free (am_congr w av (am_one_right w (ad_axis w av)) am_refl eq)
  obtain ⟨q,hq,qv⟩ := count_prime_factor w hv nv ve
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  exact ⟨q,hq,qv,cd_trans w qv ⟨a,ha,aq_comm w av (cd_axis w hv)⟩⟩

#print axioms op_power_limit
#print axioms op_common_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
