import OPFiveCofactor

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

/-- The five terms of the fourth-power reading cannot sum to zero
    modulo three, whether the base has class zero, one or minus one. -/
theorem op_missing_three (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p l a)
    (power : DivisorRead Q e o a h b) : ¬ CountDvd Q e o t b := by
  intro tb
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have de : ¬ CountDvd Q e o d e := by
    rintro ⟨i,hi,di⟩
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hi di).1)
  have odd : ¬ CountDvd Q e o d t := fun dt => de (cd_diff w hd one (cd_self w hd) dt three)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,five⟩ := plus l e
  have ha := (count_read_counts w power.2).1
  obtain ⟨z,_,pa⟩ := cd_mul w hp.1 ha
  have test := op_power_hit w hp ht pow power pa five
  obtain ⟨i,r,hi,hr,⟨v,hv,nv,rv⟩,m,ti,mr⟩ := residue_exists w hp.1 ht.1 ht.2.1
  have pr := residue_symm (residue_add_multiple w hr ht.1 ht.2.1 hi ti (an_swap w mr))
  have move : ∀ y, SameRow Q r y → CongruentCount Q e o t p y :=
    fun _ ry => residue_trans w ht.1 pr (residue_of_row w ht.1 ht.2.1 hr ry)
  obtain ⟨g,hg,gv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨u,rg⟩ := plus r g
  have ud := rc_injective w ((rc_add_step w gv rg).mp rv) three am_refl
  have rd : Within Q e o r d := ⟨g,hg,(ag_rows w am_refl am_refl ud).mp rg⟩
  rcases odd_upper w two rd with ⟨y,hy,ry⟩|eq
  · rcases count_partition w hr hy ry with ⟨ro,_⟩|⟨re,_⟩
    · have tp := residue_zero_dvd w ht.1 (move o ro)
      have ze := test.1.mpr (.inr tb)
      obtain ⟨n,hn,tn⟩ := residue_dvd_transport w ht.1 ze (cd_trans w tp ⟨a,ha,pa⟩)
      exact ht.2.2.1 (factor_one w ht.1 hn tn).1
    have tq := (test.2 (move e re)).mp tb
    have td := cd_diff w ht.1 hd (cd_self w ht.1) tq (az_rotate w four two five)
    exact read_no_back w ⟨e,one,am_one_live w,three⟩
      (divisor_within w ht.1 (roc_live w one two) td)
  obtain ⟨s,ps⟩ := plus p e
  have st := residue_add_right w ht.1 ht.2.1 (move d eq) one ps three
  have ts := residue_dvd_transport w ht.1 (residue_symm st) (cd_self w ht.1)
  have dq := (op_minus_hit w two hp ht odd ps ts pow power five).mp tb
  exact de (cd_diff w hd one ⟨d,hd,op_four w two three four⟩ dq five)

/-- Equality to five would force p times the preceding reading to be
    four. Then both factors would be two, contradicting the exclusion
    of the base prime from its own divisor sum. -/
theorem op_not_five (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p l a)
    (power : DivisorRead Q e o a h b) : ¬ SameRow Q b q := by
  intro bq
  have hd := rc_succ (count_one w) two
  obtain ⟨y,ay,cube,_⟩ := rpow_total w (cd_axis w hp.1) (rc_succ hd three)
  have py := (rpow_step w cube four).mp pow
  have hy := (tally_input w ((multiplicity_power w hp cube p).1 am_refl)).1
  have ny : ¬ SameRow Q y o := fun yo => power.1 ((am_zero w py).mpr (.inr yo))
  obtain ⟨i,u,prev,_,hu,_⟩ := divisor_read_exists w hy ny
  have unit := (readings_unit w).1
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨j,hj,pj⟩
    exact hp.2.2.1 (factor_one w hp.1 hj pj).1
  have miss := (op_chain_product w hp cube free (am_one_right w ay) prev unit prev).1
  obtain ⟨r,pu,re⟩ := op_recurrence w hp pow free
    (am_one_right w (cd_axis w (count_read_counts w power.2).1)) py unit prev power
  have pl := am_move w pu am_refl am_refl (rc_injective w re five bq)
  have dd := op_four w two three four
  have pd := (count_euclid w hp hd hd dd ⟨u,hu,pl⟩).elim (fun h => h) (fun h => h)
  obtain ⟨m,hm,pm⟩ := pd
  have me := (factor_two w hp.1 hm two pm).resolve_left hp.2.2.1
  have dp := am_congr w pm (am_one_right w (cd_axis w hp.1)) am_refl me
  have ud := (am_cancel w hp.2.1 pl (am_move w dd dp am_refl am_refl)).mpr am_refl
  exact miss ⟨m,hm,am_move w pm am_refl am_refl (am_rev ud)⟩

#print axioms op_missing_three
#print axioms op_not_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
