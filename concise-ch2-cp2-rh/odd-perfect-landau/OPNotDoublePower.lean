import OPDoubleScan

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
    be twice the removed power. -/
theorem op_not_double_power (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) :
    ¬ IntrinsicSum Q a a u := by
  intro aa
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  obtain ⟨h,b,power,_,hb,_⟩ := divisor_read_exists w ha na
  have bu := (op_chain_product w hp pow free am power base read).2
  obtain ⟨v,_,ba⟩ := cd_mul w hb ha
  have vn := ri_half_unique w (ag_distrib w aa ba ba bu) perfect am_refl
  have mb := (am_cancel w na am (aq_comm w ba (cd_axis w ha))).mpr (am_rev vn)
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ae := rpow_congr w pow (rpow_zero (cd_axis w hp.1)) am_refl ko
    have be := (divisor_read_unique w power (readings_unit w).1 ae).2
    have ue := (divisor_read_unique w base (readings_unit w).1 (am_trans mb be)).2
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      (am_trans (am_rev ((an_group w).single ((ag_rows w ae ae am_refl).mp aa) two)) ue))
  have pa := (multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nk
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  have dk := (cd_decide w (rc_succ (count_one w) two) (rpow_count pow)).resolve_right
    (fun ok => om (cd_move w ((op_power_parity w two hp op' pow power).mpr ok)
      am_refl (am_rev mb)))
  exact op_double_scan w two three four hp op' pow
    (divisor_within w (rc_succ (count_one w) two) nk dk) oa power mb base om aa

#print axioms op_not_double_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
