import OPPeakAfter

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

/-- Every p-power in the entire scan divides the product
    of (2m)! with a single power occurring at one actual input. -/
theorem op_peak_product (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hm : rc_count Q e o m) (prod : OPBatch Q e o d o m u)
    (mm : IntrinsicSum Q m m z) (fac : OPFact Q e o z v)
    (hp : CountPrime Q e o p) (pu : CountDvd Q e o p u) :
    ∃ k x b n i a t, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ Within Q e o k m ∧
      am_mul Q e o d k x ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e n ∧
      rpow_at Q e o p i a ∧ CountDvd Q e o a n ∧ am_mul Q e o v a t ∧
      OPPrimePart Q e o p u t := by
  obtain ⟨k,x,b,n,i,a,hk,nk,⟨r,hr,kr⟩,dk,xx,be,pi,an,rule⟩ := op_peak_rule w hd hm prod hp pu
  obtain ⟨s,km⟩ := (an_group w).reversible.toProbeSum.total k m
  obtain ⟨g,fr⟩ := op_fact_exists w hr
  obtain ⟨h,fs⟩ := op_fact_exists w (count_add w hk hm km)
  obtain ⟨l,hl,gh⟩ := cd_mul w (op_row_counts w fr).2 (op_row_counts w fs).2
  have ha := op_period_power_count w hp.1 pi
  obtain ⟨c,_,la⟩ := cd_mul w hl ha
  obtain ⟨t,_,va⟩ := cd_mul w (op_row_counts w fac).2 ha
  have rs := az_rotate w (an_swap w kr) km mm
  have lv := op_fact_dvd w fr fs rs fac gh
  have ct := op_pair_dvd w ha ha lv (cd_self w ha) la va
  have pass := op_peak_after w hd hp hk nk ha rule prod
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ kr km fr fs gh la
  exact ⟨k,x,b,n,i,a,t,hk,nk,⟨r,hr,kr⟩,dk,xx,be,pi,an,va,op_part_trans pass (op_part_dvd w ct)⟩

/-- Recover a specific prime when some power has been lost.
    Take a prime from the source after removing the common divisor. -/
theorem op_part_miss (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (hv : rc_count Q e o v) (miss : ¬ CountDvd Q e o u v) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p u ∧ ¬ OPPrimePart Q e o p u v := by
  obtain ⟨g,gcd⟩ := count_gcd w hu hv
  obtain ⟨r,hr,gr⟩ := gcd.2.1
  have nr : ¬ SameRow Q r o := fun ro => nu ((am_zero w gr).mpr (.inr ro))
  have ne : ¬ SameRow Q r e := fun re =>
    miss (cd_move w gcd.2.2.1 (am_rev (am_congr w gr
      (am_one_right w (cd_axis w gcd.1)) am_refl re)) am_refl)
  obtain ⟨p,hp,pr⟩ := count_prime_factor w hr nr ne
  refine ⟨p,hp,cd_trans w pr ⟨g,gcd.1,aq_comm w gr (cd_axis w hr)⟩,?_⟩
  intro pass
  have ng : ¬ SameRow Q g o := fun go => nu ((am_zero w gr).mpr (.inl go))
  obtain ⟨j,tg⟩ := tally_exists w (hit_weight w p) gcd.1 ng
  obtain ⟨k,tr⟩ := tally_exists w (hit_weight w p) hr nr
  obtain ⟨l,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  obtain ⟨a,pl,au⟩ := (multiplicity_greatest w hp (tally_product w tg tr gr jk)).1
  have ag := count_greatest w gcd (op_period_power_count w hp.1 pl) au (pass l a pl au)
  exact read_no_back w ⟨k,tally_output w (hit_weight w p) tr,(multiplicity_support w hp tr).mp pr,jk⟩
    ((multiplicity_power_test w hp tg pl).mp ag)

#print axioms op_peak_product
#print axioms op_part_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
