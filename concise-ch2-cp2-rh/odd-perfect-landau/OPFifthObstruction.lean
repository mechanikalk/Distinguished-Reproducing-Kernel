import OPFifthHalf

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


/-- A fivefold return at an odd multiplier forces a prime of
    that multiplier in class one modulo five, distinct from five. -/
theorem op_fifth_obstruction {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v)
    (va : am_mul Q e o v a u) (ke : IntrinsicSum Q k e L) (fl : CountDvd Q e o F L) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ (¬ SameRow Q q F) ∧ CongruentCount Q e o F q e := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have fe := residue_symm (residue_add_multiple w (count_one w) hl (roc_live w ht four)
    (count_one w) (am_one_right w (cd_axis w hl)) (an_swap w five))
  have hf := op_five_prime w two three four five
  obtain ⟨pd,of',_⟩ := op_fifth_length_parity w two three four hf fe
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,nA⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  have ou : ¬ CountDvd Q e o d u := fun hit => (count_euclid w pd hv ha va hit).elim ov oa
  obtain ⟨h,b,first,_,hb,_⟩ := divisor_read_exists w ha nA
  have bu := (op_chain_product w hp pow free am first base read).2
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨u',_,az⟩ := cd_mul w ha (count_add w hm hm mm)
  have target := am_move w az am_refl am_refl ((an_group w).single (ag_distrib w mm am am az) perfect)
  obtain ⟨r,_,bv⟩ := cd_mul w hb hv
  have ra := am_compose w bv va bu
  have rz := (am_cancel w nA (aq_comm w ra (cd_axis w ha)) target).mpr am_refl
  have vb := am_move w (aq_comm w bv (cd_axis w hv)) am_refl am_refl rz
  have dm := (ri_double w two).mpr mm
  have db := (count_euclid w pd hv hb vb ⟨m,hm,dm⟩).resolve_left ov
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w pd.2.1 pd.1 (op_four w two three four) dm
      (cd_trans w lb ⟨v,hv,aq_comm w vb (cd_axis w hb)⟩))
  obtain ⟨pl,J,hJ,nJ,_,jj⟩ := op_span_length w two three four hp op' pow first ke db miss
  exact op_fifth_half w two three four five hp op' pl pow first ke nJ jj
    (op_span_half w two hf.1 hJ of' fl jj) base om ou hv vb mm

#print axioms op_fifth_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
