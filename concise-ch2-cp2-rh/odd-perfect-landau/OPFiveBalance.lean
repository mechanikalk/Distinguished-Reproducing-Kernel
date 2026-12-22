import OPFiveTally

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


/-- If five divides an odd multiplier, the shorter reading either
    supplies a prime in class one modulo five there or forces that
    class at p. In the latter case a five in the other reading
    also forces such a prime, by the fivefold length theorem. -/
theorem op_five_balance {F H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v)
    (va : am_mul Q e o v a u) (fv : CountDvd Q e o F v)
    (tv : CountMultiplicity Q e o F v H) :
    (∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e) ∨
      (CongruentCount Q e o l p e ∧ CongruentCount Q e o F p e ∧
       CountMultiplicity Q e o F m H ∧ CountDvd Q e o d H ∧
       ∀ i z, DivisorRead Q e o a i z → ¬ CountDvd Q e o F z) := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have fe := residue_symm (residue_add_multiple w (count_one w) hl (roc_live w ht four)
    (count_one w) (am_one_right w (cd_axis w hl)) (an_swap w five))
  have hf := op_five_prime w two three four five
  obtain ⟨pd,of',fd⟩ := op_fifth_length_parity w two three four hf fe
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
  obtain ⟨L,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨pl,J,hJ,nJ,_,jj⟩ := op_span_length w two three four hp op' pow first ke db miss
  rcases op_five_supply w two three four five hp pow base om ou hv fv va with hit|pe
  · exact .inl hit
  rcases cd_decide w hf.1 hb with fb|missB
  · have fl := op_power_length_order w two hp hf of' pe pow first ke
      (rpow_one w (cd_axis w hf.1)) fb
    obtain ⟨q,hq,qv,_,qe⟩ := op_fifth_half w two three four five hp op' pl pow first ke nJ jj
      (op_span_half w two hf.1 hJ of' fl jj) base om ou hv vb mm
    exact .inl ⟨q,hq,qv,qe⟩
  have tm := op_five_tally w hf hb (divisor_prefix_live w ha first.2 nA).2 pd.1 pd.2.1
    missB fd vb dm hm base.1 tv
  have dh := (cd_decide w pd.1 (tally_output w (hit_weight w F) tm)).resolve_right
    (fun missH => ou (op_supplies w two base om hf tm missH))
  refine .inr ⟨pl,pe,tm,dh,?_⟩
  intro i t' scan ft
  exact missB (cd_move w ft am_refl (divisor_read_unique w scan first am_refl).2)

#print axioms op_five_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
