import OPGridMotion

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
variable {F S T J : X}

/-- A return at seven of odd length also returns at three steps.
    In the nonunit class the shorter sum contains seven and the
    original length is divisible by three. -/
theorem op_hept_donor_turn (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q t l T)
    (hq : CountPrime Q e o q) (qt : ¬ SameRow Q q T)
    (full : rpow_at Q e o q J y) (scan : DivisorRead Q e o y i z)
    (dj : CountDvd Q e o d J) (tz : CountDvd Q e o T z) (jm : IntrinsicSum Q J e m)
    (square : rpow_at Q e o q d x) (short : DivisorRead Q e o x h b) :
    (CongruentCount Q e o T q e ∧ CountDvd Q e o T m) ∨
      (CountDvd Q e o t m ∧ CountDvd Q e o T b) := by
  have one := count_one w
  have hd := rc_succ one two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w one two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have ht := count_prime_three w two three
  have prime := op_seven_prime w two three four seven
  obtain ⟨s,_,qy⟩ := cd_mul w hq.1 (count_read_counts w scan.2).1
  have hit := op_power_hit w hq prime full scan qy jm
  obtain ⟨a,ha,ae⟩ := (rc_cases hq.1).resolve_left hq.2.1
  rcases cd_decide w prime.1 ha with ⟨v,hv,tv⟩|miss
  · have unit := residue_symm (residue_add_multiple w one prime.1 prime.2.1 hv tv (an_swap w ae))
    exact .inl ⟨unit,(hit.2 unit).mp tz⟩
  have nonunit : ¬ CongruentCount Q e o T q e :=
    fun unit => miss (residue_gap_dvd w prime.1 ha (an_swap w ae) (residue_symm unit))
  have dm : ¬ CountDvd Q e o d m := by
    intro div
    obtain ⟨j,hj,dj'⟩ := cd_diff w hd one dj div jm
    exact pd.2.2.1 (factor_one w hd hj dj').1
  obtain ⟨u,hu,qx⟩ := cd_mul w hq.1 (count_read_counts w short.2).1
  obtain ⟨v,_,uu⟩ := cd_mul w hu hu
  have cube := rpow_succ square three qx
  have sixth := rpow_add w cube cube six uu
  have ve := op_prime_return w prime (bezout_translate w four six seven) hq.1
    (op_distinct_free w hq prime qt) sixth
  obtain ⟨g,um,ge⟩ := op_period_swap w prime.1 prime.2.1 cube
    (rpow_succ full jm qy) (hit.1.mpr (.inr tz))
  have cop := op_image_coprime w hd ((count_image_prime w hd pd.2.1).mp pd) dm
  have ue := op_period_consecutive w prime hu um (rpow_succ (rpow_one w (cd_axis w hu)) two uu)
    ge ve cop
  have tb := ((op_power_hit w hq prime square short qx three).1.mp ue).resolve_left nonunit
  refine .inr ⟨?_,tb⟩
  apply (cd_decide w ht.1 (rc_succ (rpow_count full) jm)).resolve_right
  intro free
  have cop' := op_image_coprime w ht.1 ((count_image_prime w ht.1 ht.2.1).mp ht) free
  exact nonunit (op_period_consecutive w prime hq.1 (rpow_succ full jm qy) cube
    (hit.1.mpr (.inr tz)) ue cop')

#print axioms op_hept_donor_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
