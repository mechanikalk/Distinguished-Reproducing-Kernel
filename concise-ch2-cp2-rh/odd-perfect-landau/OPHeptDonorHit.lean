import OPHeptDonorTurn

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

/-- The square of an odd prime already exceeds seven. Hence a
    nonempty even power whose sum divides seven times a power of r
    must supply r in that sum. -/
theorem op_hept_donor_hit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q t l T)
    (hr : CountPrime Q e o r) (rt : ¬ SameRow Q r T)
    (pow : rpow_at Q e o r k a) (ta : am_mul Q e o T a u)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q J y) (scan : DivisorRead Q e o y i z)
    (dj : CountDvd Q e o d J) (tz : CountDvd Q e o T z) (zu : CountDvd Q e o z u) :
    CountDvd Q e o r z := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have prime := op_seven_prime w two three four seven
  have ha := op_period_power_count w hr.1 pow
  have hz := (count_read_counts w scan.2).2.2
  apply (cd_decide w hr.1 hz).resolve_right
  intro miss
  have free := op_distinct_free w prime hr (fun eq => rt (am_rev eq))
  have zt := (op_base_hits w hr pow prime.1 free (aq_comm w ta (cd_axis w ha)) hz).mp
    ⟨zu,miss⟩
  have nj : ¬ SameRow Q J o := by
    intro jo
    have ye := rpow_congr w full (rpow_zero (cd_axis w hq.1)) am_refl jo
    have ze := (divisor_read_unique w scan (readings_unit w).1 ye).2
    obtain ⟨g,hg,tg⟩ := cd_move w tz am_refl ze
    exact prime.2.2.1 (factor_one w prime.1 hg tg).1
  obtain ⟨x,hx,qq⟩ := cd_mul w hq.1 hq.1
  have square := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  have weight := (multiplicity_power w hq full q).1 am_refl
  have xy := (multiplicity_power_test w hq weight square).mpr (divisor_within w hd nj dj)
  have tq := (op_odd_prime_gap w two three five hq oq).1
  obtain ⟨v,_,tt⟩ := cd_mul w ht ht
  have xv := op_mul_limits w hq.1 ht tq tq tt qq
  have sv := ad_right w (an_group w) three ((ri_double w two).mpr six) am_one_left tt
  have se := bezout_translate w four six seven
  have tv : Smaller Q e o T v :=
    ⟨d,hd,roc_live w one two,bezout_translate w (an_swap w three) se sv⟩
  exact read_no_back w tv (within_trans w xv (within_trans w (divisor_within w hx scan.1 xy)
    (within_trans w (op_sum_bound w scan) (divisor_within w hz prime.2.1 zt))))

#print axioms op_hept_donor_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
