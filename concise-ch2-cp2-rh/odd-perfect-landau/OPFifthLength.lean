import OPFifthLengthOrder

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

/-- A multiplier F² at a prime F in class one modulo four
    forces the same class at p. Its odd half-length contains F. -/
theorem op_fifth_length_general {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hf : CountPrime Q e o F)
    (fe : CongruentCount Q e o l F e) (ff : am_mul Q e o F F g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (ga : am_mul Q e o g a u) (ke : IntrinsicSum Q k e L) :
    CongruentCount Q e o l p e ∧ ∃ J, rc_count Q e o J ∧ (¬ SameRow Q J o) ∧
      (¬ CountDvd Q e o d J) ∧ IntrinsicSum Q J J L ∧ CountDvd Q e o F J := by
  obtain ⟨pd,of',_⟩ := op_fifth_length_parity w two three four hf fe
  have hg := count_mul w hf.1 hf.1 ff
  have og : ¬ CountDvd Q e o d g := fun hit => (count_euclid w pd hf.1 hf.1 ff hit).elim of' of'
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,nA⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  have ou : ¬ CountDvd Q e o d u := fun hit => (count_euclid w pd hg ha ga hit).elim og oa
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base om).mp ou
  obtain ⟨h,b,first,_,hb,_⟩ := divisor_read_exists w ha nA
  have bu := (op_chain_product w hp pow free am first base read).2
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨v,_,az⟩ := cd_mul w ha (count_add w hm hm mm)
  have target := am_move w az am_refl am_refl ((an_group w).single (ag_distrib w mm am am az) perfect)
  obtain ⟨r,_,bg⟩ := cd_mul w hb hg
  have ra := am_compose w bg ga bu
  have rz := (am_cancel w nA (aq_comm w ra (cd_axis w ha)) target).mpr am_refl
  have gb := am_move w (aq_comm w bg (cd_axis w hg)) am_refl am_refl rz
  have dm := (ri_double w two).mpr mm
  have db := (count_euclid w pd hg hb gb ⟨m,hm,dm⟩).resolve_left og
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w pd.2.1 pd.1 (op_four w two three four) dm
      (cd_trans w lb ⟨g,hg,aq_comm w gb (cd_axis w hb)⟩))
  obtain ⟨pl,J,hJ,nJ,oj,jj⟩ := op_span_length w two three four hp op' pow first ke db miss
  have fl := op_fifth_length_order w two three four hf fe ff hp pl pow first base hy yy ga gb mm ke
  exact ⟨pl,J,hJ,nJ,oj,jj,op_span_half w two hf.1 hJ of' fl jj⟩

theorem op_fifth_length {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (ff : am_mul Q e o F F g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (ga : am_mul Q e o g a u) (ke : IntrinsicSum Q k e L) :
    CongruentCount Q e o l p e ∧ ∃ J, rc_count Q e o J ∧ (¬ SameRow Q J o) ∧
      (¬ CountDvd Q e o d J) ∧ IntrinsicSum Q J J L ∧ CountDvd Q e o F J := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have fe := residue_symm (residue_add_multiple w (count_one w) hl (roc_live w ht four)
    (count_one w) (am_one_right w (cd_axis w hl)) (an_swap w five))
  exact op_fifth_length_general w two three four (op_five_prime w two three four five) fe ff
    read odd perfect hp pow pa base am free ga ke

#print axioms op_fifth_length_general
#print axioms op_fifth_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
