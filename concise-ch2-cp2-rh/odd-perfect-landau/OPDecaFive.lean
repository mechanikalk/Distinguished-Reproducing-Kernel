import OPDecaFiveSource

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

/-- The full power of five supplies three and misses five.
    In the complement the odd reading must then be five times a
    power of three. Its fourth-power contribution cannot supply three. -/
theorem op_deca_five {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (ten : IntrinsicSum Q F F S)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a) (sa : am_mul Q e o S a u)
    (base : DivisorRead Q e o m c u) (om : ¬ CountDvd Q e o d m)
    (full : rpow_at Q e o F j y) (oj : ¬ CountDvd Q e o d j)
    (yr : am_mul Q e o y r m) (fr : ¬ CountDvd Q e o F r)
    (rest : DivisorRead Q e o r h v) (ov : ¬ CountDvd Q e o d v) : False := by
  have ht := count_prime_three w two three
  have hf := op_five_prime w two three four five
  have hy := op_period_power_count w hf.1 full
  obtain ⟨i,b,first,_,hb,_⟩ := divisor_read_exists w hy (op_pow_live w hf.2.1 full)
  obtain ⟨fb,bv⟩ := op_chain_product w hf full fr yr first rest base
  obtain ⟨hr,_,hv⟩ := count_read_counts w rest.2
  obtain ⟨ot,tb⟩ := op_deca_five_source w two three four five full oj first
  have ha := op_period_power_count w hp.1 pow
  obtain ⟨x,hx,fa⟩ := cd_mul w hf.1 ha
  have xx := ad_right w (an_group w) ten fa fa sa
  have tu : CountDvd Q e o t u := cd_trans w tb ⟨v,hv,bv⟩
  have tx := op_span_half w two ht.1 hx ot tu xx
  have tf : Smaller Q e o t F := ⟨d,rc_succ (count_one w) two,roc_live w (count_one w) two,
    az_rotate w four two five⟩
  have ft : ¬ SameRow Q F t := fun eq =>
    read_no_back w tf ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
  have ta := (count_euclid w ht hf.1 ha fa tx).resolve_left (op_distinct_free w hf ht ft)
  have pt := (hs_row_cases w p t).resolve_right fun ne =>
    (multiplicity_support w ht ((multiplicity_power w hp pow t).2 ne)).mp ta am_refl
  have fx : CountDvd Q e o F x := ⟨a,ha,fa⟩
  have fu := cd_add w fx fx xx
  obtain ⟨z,hz,fz⟩ := (count_euclid w hf hb hv bv fu).resolve_left fb
  have vu : CountDvd Q e o v u := ⟨b,hb,aq_comm w bv (cd_axis w hv)⟩
  have za := op_unscale w hf.2.1 hz fz fa (op_span_half w two hv hx ov vu xx)
  obtain ⟨n,tn⟩ := op_local_factor w ht (rpow_move w pow pt am_refl am_refl) hz za
  have odd : ¬ CountDvd Q e o d r := fun dr =>
    om (cd_trans w dr ⟨y,hy,aq_comm w yr (cd_axis w hr)⟩)
  obtain ⟨q,g,s,i',u',h',b',y',c',s',hq,_,_,fourth,_,scan,_,_,hit,_⟩ :=
    op_five_split w two three four five ht ot (fun eq => ft (am_rev eq)) tn fz rest odd ov
  exact op_missing_three w two three four hq fourth scan hit

#print axioms op_deca_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
