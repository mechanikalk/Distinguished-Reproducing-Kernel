import OPThreeScan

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

/-- At every full power of an odd perfect count, σ(m) cannot
    be three times the removed power. -/
theorem op_not_three_power (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) :
    ¬ am_mul Q e o t a u := by
  intro ta
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  obtain ⟨h,b,power,_,hb,_⟩ := divisor_read_exists w ha na
  have bu := (op_chain_product w hp pow free am power base read).2
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := count_prime_three w two three
  have td := fixed_small_nonmultiple w ht.1 ht.2.1 hd nd ⟨e,count_one w,am_one_live w,three⟩
  have dt : ¬ CountDvd Q e o d t := by
    intro hit
    obtain ⟨v,hv,dv⟩ := cd_diff w hd (count_one w) (cd_self w hd) hit three
    exact am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero
      (ra_origin w) e).1 (factor_one w hd hv dv).1)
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
  exact op_three_scan w two three four hp op' ne pow power base om ou ta tb mm

#print axioms op_not_three_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
