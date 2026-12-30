import OPNonaScan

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

/-- Extract the two complementary readings at nine without
    requiring a primality assumption on the multiplier. -/
theorem op_nona_miss {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (na : am_mul Q e o N a u) : False := by
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,nA⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  obtain ⟨h,b,first,_,hb,_⟩ := divisor_read_exists w ha nA
  have bu := (op_chain_product w hp pow free am first base read).2
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := count_prime_three w two three
  have hN := count_mul w ht.1 ht.1 tt
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨v,_,az⟩ := cd_mul w ha (count_add w hm hm mm)
  have target := am_move w az am_refl am_refl ((an_group w).single (ag_distrib w mm am am az) perfect)
  obtain ⟨r,_,bn⟩ := cd_mul w hb hN
  have ra := am_compose w bn na bu
  have rz := (am_cancel w nA (aq_comm w ra (cd_axis w ha)) target).mpr am_refl
  have nb := am_move w (aq_comm w bn (cd_axis w hN)) am_refl am_refl rz
  have td := fixed_small_nonmultiple w ht.1 ht.2.1 hd nd ⟨e,count_one w,am_one_live w,three⟩
  have dm := (ri_double w two).mpr mm
  have sq := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  have nm := op_power_cancel w ht sq hd hm td dm ⟨b,hb,nb⟩
  have tm := cd_trans w (show CountDvd Q e o t N from ⟨t,ht.1,tt⟩) nm
  have pt : ¬ SameRow Q p t := fun eq => free (cd_move w tm (am_rev eq) am_refl)
  obtain ⟨g,hg,tb⟩ := cd_mul w ht.1 hb
  have db := op_peel w ht hb tb hd td
    (op_peel w ht hg (op_reassociate w tt tb nb) hd td ⟨m,hm,dm⟩)
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w nd hd (op_four w two three four) dm
      (cd_trans w lb ⟨N,hN,aq_comm w nb (cd_axis w hb)⟩))
  have pl := (op_both_classes w two three four hp op' pow first db miss).1
  exact op_nona_scan w two three four five tt hp pl op' pt pow first db base om
    (op_tri_odd w two three hp op' sq pow na) nm na nb mm

#print axioms op_nona_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
