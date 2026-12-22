import OPForkWindow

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

/-- A five in the odd reading of an odd count comes from a full
    power of even exponent. Its shorter reading at length five
    contains exactly one five and a nonunit cofactor. -/
theorem op_five_supply_prime {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m)
    (ou : ¬ CountDvd Q e o d u) (fu : CountDvd Q e o F u) :
    ∃ r, CountPrime Q e o r ∧ CountDvd Q e o r u ∧ CongruentCount Q e o F r e := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hf := op_five_prime w two three four five
  obtain ⟨q,k,a,h,b,hq,_,_,tk,full,read,fb⟩ := op_donor w base hf fu
  have dk := (cd_decide w hd (tally_output w (hit_weight w q) tk)).resolve_right
    (fun miss => ou (op_supplies w two base om hq tk miss))
  obtain ⟨n,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨qe,hit⟩ := op_five_hit w two three four five hq hf full read ke dk fb
  obtain ⟨x,_,fourth,_⟩ := rpow_total w (cd_axis w hq.1) hl
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hq fourth q).1 am_refl)
  obtain ⟨i,s,short,_⟩ := divisor_read_exists w hx nx
  have su := op_donor_return w base hq tk full read
    (op_length_dvd w hq fourth short full read five ke hit)
  obtain ⟨c,hc,fc,miss⟩ := op_five_cofactor w two three four five hq hf qe fourth short
  have nc : ¬ SameRow Q c o := fun co => miss (cd_zero w hf.1 co)
  have ce : ¬ SameRow Q c e := fun eq => op_not_five w two three four five hq fourth short
    (am_congr w fc (am_one_right w (cd_axis w hf.1)) am_refl eq)
  obtain ⟨r,hr,rc⟩ := count_prime_factor w hc nc ce
  have rs := cd_trans w rc ⟨F,hf.1,aq_comm w fc (cd_axis w hc)⟩
  have diff : ¬ SameRow Q r F := fun eq => miss (cd_move w rc eq am_refl)
  exact ⟨r,hr,cd_trans w rs su,op_period_five_class w two three four five hr hq fourth short rs diff⟩

/-- The prime supplied by the shorter reading either divides
    the multiplier or identifies p in class one modulo five. -/
theorem op_five_supply {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m)
    (ou : ¬ CountDvd Q e o d u) (hv : rc_count Q e o v)
    (fv : CountDvd Q e o F v) (va : am_mul Q e o v a u) :
    (∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e) ∨
      CongruentCount Q e o F p e := by
  have hf := op_five_prime w two three four five
  have ha := op_period_power_count w hp.1 pow
  obtain ⟨r,hr,ru,re⟩ := op_five_supply_prime w two three four five base om ou
    (cd_trans w fv ⟨a,ha,va⟩)
  rcases count_euclid w hr hv ha va ru with rv|ra
  · exact .inl ⟨r,hr,rv,re⟩
  have pr := (hs_row_cases w p r).resolve_right fun miss =>
    (multiplicity_support w hr ((multiplicity_power w hp pow r).2 miss)).mp ra am_refl
  exact .inr (residue_trans w hf.1 (residue_of_row w hf.1 hf.2.1 hp.1 pr) re)

#print axioms op_five_supply_prime
#print axioms op_five_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
