import OPPrimeScaleBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Passing from L to J = L+1 increases the cube by L² + LJ + J².
    Each of the last two terms fits in twice L². Five copies of L²
    therefore cover the increase and fit inside L³. -/
theorem op_prime_scale_step {F L J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (gg : am_mul Q e o F F g) (hL : rc_count Q e o L) (big : Within Q e o g L)
    (ljStep : IntrinsicSum Q L e J) (ll : am_mul Q e o L L x) (cube : am_mul Q e o L x y)
    (ll' : am_mul Q e o J J u) (cube' : am_mul Q e o J u v)
    (dbl : am_mul Q e o d y z) : Within Q e o v z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  have nF := roc_live w hl five
  have fL := within_trans w (divisor_within w hF (aq_live w gg nF nF) ⟨F,hF,gg⟩) big
  have tL : Within Q e o t L := within_trans w ⟨d,hd,az_rotate w four two five⟩ fL
  have hJ := rc_succ hL ljStep
  have hx := count_mul w hL hL ll
  obtain ⟨a,_,lj⟩ := cd_mul w hL hJ
  obtain ⟨b,_,dx⟩ := cd_mul w hd hx
  have ub := op_double_growth_square w two three hL tL ljStep ll dx ll'
  have ab := op_target_bound w hJ ⟨e,one,ljStep⟩ lj ll' ub
  obtain ⟨c,_,xj⟩ := cd_mul w hx hJ
  obtain ⟨r,_,lu⟩ := cd_mul w hL (count_mul w hJ hJ ll')
  have xl := aq_comm w cube (cd_axis w hx)
  have yx := ag_distrib w ljStep xl (am_one_right w (cd_axis w hx)) xj
  have ca := ag_distrib w (ad_right w law ljStep lj am_one_left ll')
    (op_reassociate w ll lj xj) lj lu
  have ru := ad_right w law ljStep lu am_one_left cube'
  obtain ⟨s,au⟩ := plus a u
  obtain ⟨n,xs⟩ := plus x s
  have yn := az_rotate w yx xs (az_rotate w ca au ru)
  obtain ⟨i,_,lx⟩ := cd_mul w hl hx
  obtain ⟨m,_,fx⟩ := cd_mul w hF hx
  have bb := ad_right w law (az_rotate w three two four) dx dx lx
  have xi := ad_right w law (an_swap w five) am_one_left lx fx
  have nm := (op_shift w xs xi).mpr (op_limit_add w ab ub au bb)
  have my := op_within_mul w hx fL (aq_comm w fx (cd_axis w hx)) xl
  exact (op_shift w yn ((ri_double w two).mp dbl)).mpr (within_trans w nm my)

#print axioms op_prime_scale_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
