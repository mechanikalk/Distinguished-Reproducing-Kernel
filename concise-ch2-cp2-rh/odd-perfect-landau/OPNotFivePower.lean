import OPFiveScan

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

/-- A prime multiplier is itself a divisor of the remainder.
    The complementary sum and the removed prime are then both odd. -/
theorem op_prime_multiplier (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : CountPrime Q e o t)
    (td : ¬ CountDvd Q e o t d) (dt : ¬ CountDvd Q e o d t)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) (ta : am_mul Q e o t a u) :
    CountDvd Q e o t m ∧ (¬ SameRow Q p t) ∧ (¬ CountDvd Q e o d p) ∧
    (¬ CountDvd Q e o d m) ∧ (¬ CountDvd Q e o d u) ∧
    ∃ h b z, DivisorRead Q e o a h b ∧ am_mul Q e o t b z ∧ IntrinsicSum Q m m z := by
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  obtain ⟨h,b,power,_,hb,_⟩ := divisor_read_exists w ha na
  have bu := (op_chain_product w hp pow free am power base read).2
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨v,_,az⟩ := cd_mul w ha (count_add w hm hm mm)
  have target := am_move w az am_refl am_refl ((an_group w).single (ag_distrib w mm am am az) perfect)
  obtain ⟨r,_,bt⟩ := cd_mul w hb ht.1
  have ra := am_compose w bt ta bu
  have rz := (am_cancel w na (aq_comm w ra (cd_axis w ha)) target).mpr am_refl
  have tb := am_move w (aq_comm w bt (cd_axis w ht.1)) am_refl am_refl rz
  have tm := (count_euclid w ht hd hm ((ri_double w two).mpr mm) ⟨b,hb,tb⟩).resolve_left td
  have ne : ¬ SameRow Q p t := fun pt => free (cd_move w tm (am_rev pt) am_refl)
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ae := rpow_congr w pow (rpow_zero (cd_axis w hp.1)) am_refl ko
    have be := (divisor_read_unique w power (readings_unit w).1 ae).2
    have zt := am_congr w tb (am_one_right w (cd_axis w ht.1)) am_refl be
    exact dt (cd_move w ⟨m,hm,(ri_double w two).mpr mm⟩ am_refl zt)
  have pa := (multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nk
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have ou : ¬ CountDvd Q e o d u := fun du =>
    oa ((count_euclid w pd ht.1 ha ta du).resolve_left dt)
  exact ⟨tm,ne,op',om,ou,h,b,z,power,tb,mm⟩

theorem op_not_five_power (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) :
    ¬ am_mul Q e o g a u := by
  intro ga
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hg := op_five_prime w two three four five
  have gd := fixed_small_nonmultiple w hg.1 hg.2.1 hd nd
    ⟨t,rc_succ hd three,roc_live w hd three,an_swap w (az_rotate w four two five)⟩
  have dg : ¬ CountDvd Q e o d g := by
    intro hit
    have dl := op_four w two three four
    obtain ⟨v,hv,dv⟩ := cd_diff w hd (count_one w) ⟨d,hd,dl⟩ hit five
    exact am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero
      (ra_origin w) e).1 (factor_one w hd hv dv).1)
  obtain ⟨_,ne,op',om,ou,h,b,z,power,gb,mm⟩ :=
    op_prime_multiplier w two hg gd dg read odd perfect hp pow base am free ga
  exact op_five_scan w two three four five hp op' ne pow power base om ou ga gb mm

#print axioms op_prime_multiplier
#print axioms op_not_five_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
