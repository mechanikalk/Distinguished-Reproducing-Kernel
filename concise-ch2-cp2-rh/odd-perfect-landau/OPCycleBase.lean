import OPCycleIndex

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

/-- At a positive exponent the predecessor of the sum has
    exactly one copy of the base, by the shorter scan. -/
theorem op_sum_predecessor (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y h b) (nj : ¬ SameRow Q j o)
    (br : SameRow Q b r) (le : IntrinsicSum Q l e r) :
    ∃ u, rc_count Q e o u ∧ am_mul Q e o q u l ∧ ¬ CountDvd Q e o q u := by
  obtain ⟨i,hi,ie⟩ := (rc_cases (rpow_count full)).resolve_left nj
  obtain ⟨x,_,qi,_⟩ := rpow_total w (cd_axis w hq.1) hi
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hq qi q).1 am_refl)
  obtain ⟨c,u,scan,_,hu,_⟩ := divisor_read_exists w hx nx
  have ye := am_one_right w (cd_axis w (count_read_counts w power.2).1)
  have free : ¬ CountDvd Q e o q e := by
    rintro ⟨v,hv,qv⟩
    exact hq.2.2.1 (factor_one w hq.1 hv qv).1
  obtain ⟨v,qu,ve⟩ := op_recurrence w hq full free ye ((rpow_step w qi ie).mp full)
    (readings_unit w).1 scan power
  exact ⟨u,hu,am_move w qu am_refl am_refl (rc_injective w ve le br),
    (op_chain_product w hq qi free (am_one_right w (cd_axis w hx)) scan (readings_unit w).1 scan).1⟩

/-- On every divisor of r−1 the first length reads p.
    The successor of that length therefore reads twice C. -/
theorem op_cycle_class (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (first : DivisorRead Q e o a h b) (bp : SameRow Q b p)
    (pe : IntrinsicSum Q p e n) (ke : IntrinsicSum Q k e g)
    (ge : IntrinsicSum Q g e u) (le : IntrinsicSum Q l e r)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (ql : CountDvd Q e o q l) :
    CountDvd Q e o q n ↔ CountDvd Q e o q u := by
  obtain ⟨t,ht,qt⟩ := ql
  have re := residue_symm (residue_add_multiple w (count_one w) hq nq ht qt (an_swap w le))
  have bg := op_power_residue w hr pow first hq nq re ke
  have pg := residue_trans w hq (residue_symm (residue_of_row w hq nq
    (count_read_counts w first.2).2.2 bp)) bg
  have nu := residue_add_right w hq nq pg (count_one w) pe ge
  exact ⟨residue_dvd_transport w hq nu,residue_dvd_transport w hq (residue_symm nu)⟩

/-- Every exact contribution puts its base in the successor
    of the first length. -/
theorem op_cycle_base (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (first : DivisorRead Q e o a h b) (bp : SameRow Q b p)
    (pe : IntrinsicSum Q p e n) (dbl : IntrinsicSum Q x x n)
    (ke : IntrinsicSum Q k e g) (ge : IntrinsicSum Q g e u)
    (le : IntrinsicSum Q l e r) (exactAt : OPExactAt Q e o r x q) :
    CountDvd Q e o q l ∧ CountDvd Q e o q u := by
  obtain ⟨hq,qx,j,y,c,s,tj,full,power,sr⟩ := exactAt
  obtain ⟨v,hv,qv,_⟩ := op_sum_predecessor w hq full power
    ((multiplicity_support w hq tj).mp qx) sr le
  have ql : CountDvd Q e o q l := ⟨v,hv,qv⟩
  exact ⟨ql,(op_cycle_class w hr pow first bp pe ke ge le hq.1 hq.2.1 ql).mp
    (cd_add w qx qx dbl)⟩

#print axioms op_sum_predecessor
#print axioms op_cycle_class
#print axioms op_cycle_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
