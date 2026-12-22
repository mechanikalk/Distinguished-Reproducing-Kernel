import OPHeptDonorHit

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

/-- In the unit class use the length-seven sum. In either other
    returning class the length-three sum contains both primes,
    so every remaining factor is a power of r. -/
theorem op_hept_donor_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q t l T)
    (hr : CountPrime Q e o r) (dr : ¬ CountDvd Q e o d r)
    (rt : ¬ SameRow Q r T) (miss : ¬ CountDvd Q e o r t)
    (pow : rpow_at Q e o r k a) (ta : am_mul Q e o T a u)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q) (qt : ¬ SameRow Q q T)
    (full : rpow_at Q e o q J y) (scan : DivisorRead Q e o y i z)
    (dj : CountDvd Q e o d J) (tz : CountDvd Q e o T z) (zu : CountDvd Q e o z u) :
    SameRow Q J d ∨ SameRow Q J S := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have prime := op_seven_prime w two three four seven
  obtain ⟨m,jm⟩ := (an_group w).reversible.toProbeSum.total J e
  obtain ⟨x,hx,qq⟩ := cd_mul w hq.1 hq.1
  have square := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  obtain ⟨h,b,short,_,hb,_⟩ := divisor_read_exists w hx (aq_live w qq hq.2.1 hq.2.1)
  rcases op_hept_donor_turn w two three four six seven hq qt full scan dj tz jm square short
      with ⟨unit,tm⟩|⟨tm,tb⟩
  · exact .inr (op_donor_prime_length w two (count_add w ht ht six)
      (bezout_translate w four six seven) prime hr dr rt hq unit full scan jm tm pow ta zu)
  have bz := op_length_dvd w hq square short full scan three jm tm
  have rb := op_hept_donor_hit w two three four five six seven hr rt pow ta hq oq
    square short (cd_self w hd) tb (cd_trans w bz zu)
  obtain ⟨c,hc,ce⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have free : ¬ CountDvd Q e o r c := by
    rintro ⟨g,hg,rg⟩
    have qe := residue_symm (residue_add_multiple w (count_one w) hr.1 hr.2.1 hg rg (an_swap w ce))
    exact miss (residue_dvd_transport w hr.1 (op_power_residue w hq square short hr.1 hr.2.1 qe three) rb)
  obtain ⟨g,hg,tg⟩ := tb
  obtain ⟨s,hs,bs⟩ := bz
  obtain ⟨n,hn,gs⟩ := cd_mul w hg hs
  have na := op_unscale w prime.2.1 hn (op_reassociate w tg gs bs) ta zu
  have sa := cd_trans w (show CountDvd Q e o s n from ⟨g,hg,aq_comm w gs (cd_axis w hs)⟩) na
  obtain ⟨j,rj⟩ := op_local_factor w hr pow hs sa
  exact .inl (op_donor_three_length w two hr dr hq hc ce free square short full scan
    three jm tm rb rj bs)

#print axioms op_hept_donor_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
