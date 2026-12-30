import OPPrimeScaleGrowth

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

/-- A prime multiplier has square strictly above the length. -/
theorem op_prime_scale_short {F S L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hS : CountPrime Q e o S) (sd : ¬ CountDvd Q e o S d) (ds : ¬ CountDvd Q e o d S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) (sa : am_mul Q e o S a u)
    (ke : IntrinsicSum Q k e L) (ss : am_mul Q e o S S r) : Smaller Q e o L r := by
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  have hF := rc_succ hl five
  have hL := rc_succ (rpow_count pow) ke
  obtain ⟨fp,fs⟩ := op_prime_scale_floor w two three four five hS sd ds
    read odd perfect hp pow base am free sa
  refine (op_bound w (count_mul w hS.1 hS.1 ss) hL).resolve_left ?_
  intro rl
  obtain ⟨g,_,gg⟩ := cd_mul w hF hF
  have big := within_trans w (op_mul_limits w hS.1 hF fs fs gg ss) rl
  obtain ⟨W,hW,sl⟩ := cd_mul w hS.1 hL
  obtain ⟨N,hN,sq⟩ := cd_mul w hW hW
  obtain ⟨x,hx,nn⟩ := cd_mul w hN hN
  obtain ⟨y,hy,px⟩ := cd_mul w hp.1 hx
  obtain ⟨z,_,ly⟩ := cd_mul w hl hy
  have za := op_prime_scale_growth w two three four five hS.1 ss gg hp.1 fp pow ke big rl sl sq nn px ly
  obtain ⟨⟨b,hb,_,ab⟩,mz⟩ := op_prime_scale w two three four hS sd ds
    read odd perfect hp pow base am free sa ke sl sq nn px ly
  exact read_no_back w za (within_trans w ⟨b,hb,ab⟩ mz)

#print axioms op_prime_scale_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
