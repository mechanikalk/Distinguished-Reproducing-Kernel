import OPFortBack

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

/-- The cube of three has successor four times seven.
    Consequently a return of three modulo seven has even length. -/
theorem op_fort_length_cube {S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (os : ¬ CountDvd Q e o d S) (tj : rpow_at Q e o t j a)
    (ae : CongruentCount Q e o S a e) : CountDvd Q e o d j := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hs := op_seven_prime w two three four seven
  obtain ⟨b,_,td⟩ := cd_mul w ht hd
  obtain ⟨x,hx,tt⟩ := cd_mul w ht ht
  have bt := ag_distrib w three td (am_one_right w (cd_axis w ht)) tt
  have be := bezout_translate w four ((ri_double w two).mp (aq_comm w td (cd_axis w hd))) seven
  have sd := bezout_translate w (an_swap w three) be bt
  obtain ⟨v,_,ts⟩ := cd_mul w ht hs.1
  obtain ⟨n,hn,tx⟩ := cd_mul w ht hx
  obtain ⟨z,_,ls⟩ := cd_mul w hl hs.1
  have vb := ag_distrib w sd ts td tx
  have vs := ad_right w (an_group w) four ts am_one_left ls
  have ne := bezout_translate w be vb vs
  have sq := rpow_succ (rpow_one w (cd_axis w ht)) two tt
  obtain ⟨u,nj,ue⟩ := op_period_swap w hs.1 hs.2.1 (rpow_succ sq three tx) tj ae
  exact op_negate_power w two hs os hn ne ⟨l,hl,aq_comm w ls (cd_axis w hs.1)⟩ nj ue

/-- An odd reading forces an odd return length. A factor seven
    in that reading then excludes the base three. -/
theorem op_fort_length_base {S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) (os : ¬ CountDvd Q e o d S)
    (ob : ¬ CountDvd Q e o d b) (hit : CountDvd Q e o S b) : ¬ SameRow Q p t := by
  intro pt
  have one := count_one w
  have hd := rc_succ one two
  have hs := op_seven_prime w two three four seven
  obtain ⟨x,_,pa⟩ := cd_mul w hp.1 (count_read_counts w first.2).1
  have xe := (op_power_hit w hp hs pow first pa ke).1.mpr (.inr hit)
  have tj := rpow_move w (rpow_succ pow ke pa) pt am_refl am_refl
  have dj := op_fort_length_cube w two three four seven os tj xe
  have dk := (cd_decide w hd (rpow_count pow)).resolve_right
    (fun ok => ob ((op_power_parity w two hp odd pow first).mpr ok))
  obtain ⟨v,hv,dv⟩ := cd_diff w hd one dk dj ke
  exact am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hv dv).1)

#print axioms op_fort_length_cube
#print axioms op_fort_length_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
