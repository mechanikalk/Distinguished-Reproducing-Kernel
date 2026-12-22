import OPHeptDonorCorrection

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

/-- The length-three correction would make r divide q+30.
    The quotient is one, so q shares the unit class of r modulo
    three. Its square sum would then put three in 7r. -/
theorem op_hept_short (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q t l T)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q) (low : Within Q e o T q)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q) (vv : am_mul Q e o T h v)
    (full : rpow_at Q e o q d y) (scan : DivisorRead Q e o y i z)
    (fr : am_mul Q e o T r z) (lu : am_mul Q e o l v u)
    (eq : CongruentCount Q e o r t u) : False := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have prime := op_seven_prime w two three four seven
  obtain ⟨p,m,qe,qp,me⟩ := op_square_terms w two hq full scan am_refl
  have hp := rc_succ hq.1 qe
  obtain ⟨n,_,tp⟩ := cd_mul w prime.1 hp
  have nm := op_within_mul w hp low (aq_comm w tp (cd_axis w hp)) (aq_comm w qp (cd_axis w hp))
  have pr := op_limit_cancel w prime.1 prime.2.1 hp hr.1 tp fr
    (within_trans w nm ⟨e,count_one w,me⟩)
  have tr := within_trans w low (within_trans w ⟨e,count_one w,qe⟩ pr)
  have small : Smaller Q e o t T := ⟨l,hl,roc_live w ht.1 four,seven⟩
  have miss : ¬ CountDvd Q e o r t := fun rt =>
    read_no_back w small (within_trans w tr (divisor_within w hr.1 ht.2.1 rt))
  obtain ⟨b,_,lb⟩ := cd_mul w hl prime.1
  obtain ⟨k,bd⟩ := law.reversible.toProbeSum.total b d
  obtain ⟨g,qk⟩ := law.reversible.toProbeSum.total q k
  obtain ⟨c,_,fc⟩ := cd_mul w (count_add w ht.1 hd five) hr.1
  have rg := op_hept_shift_dvd w two three four seven hr hq miss hh he vv qe qp me fr lu eq lb bd qk
  have gc := op_hept_shift_bound w two three four five seven hr hq low qe pr lb bd qk fc
  obtain ⟨dk,tk⟩ := op_hept_shift_factors w two three four six seven lb bd
  obtain ⟨dg,tg⟩ := op_hept_shift_free w two three four seven hq low dk tk qk
  have gr := op_hept_shift_unit w two three five hr dg tg rg fc gc
  have rt : ¬ SameRow Q r t := fun row => miss (cd_move w (cd_self w hr.1) am_refl row)
  have rz : CountDvd Q e o r z := ⟨T,prime.1,aq_comm w fr (cd_axis w hr.1)⟩
  have re := op_period_prime_class w ht hr hq full scan three rz rt
  obtain ⟨a,ha,ta⟩ := tk
  have qr := residue_add_multiple w hq.1 ht.1 ht.2.1 ha ta ((ag_rows w am_refl am_refl gr).mp qk)
  have unit := residue_trans w ht.1 qr re
  have zt := op_power_residue w hq full scan ht.1 ht.2.1 unit three
  have tz := residue_dvd_transport w ht.1 (residue_symm zt) (cd_self w ht.1)
  have free := op_distinct_free w prime ht (fun row =>
    read_no_back w small ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr row⟩)
  exact tg (cd_move w ((count_euclid w ht prime.1 hr.1 fr tz).resolve_left free) am_refl (am_rev gr))

#print axioms op_hept_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
