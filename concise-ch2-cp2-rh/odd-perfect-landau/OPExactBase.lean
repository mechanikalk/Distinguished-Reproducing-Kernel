import OPExactOrder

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

/-- Compare scans at the same exponent. At a successor the two
    products bracket the product of the larger base and the
    smaller previous reading. Equality lets us cancel that reading. -/
theorem op_exact_monotone (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (hp : CountPrime Q e o p) (qp : Within Q e o q p)
    (first : rpow_at Q e o q j y) (second : rpow_at Q e o p j x)
    (scan : DivisorRead Q e o y h b) (other : DivisorRead Q e o x i a) :
    Within Q e o b a ∧ ((¬ SameRow Q j o) → SameRow Q b a → SameRow Q q p) := by
  have unit := (readings_unit w).1
  have free : ∀ r, CountPrime Q e o r → ¬ CountDvd Q e o r e := by
    rintro r hr ⟨v,hv,rv⟩
    exact hr.2.2.1 (factor_one w hr.1 hv rv).1
  refine rc_induct (rpow_count first) (fun j => ∀ y x h b i a,
    rpow_at Q e o q j y → rpow_at Q e o p j x →
    DivisorRead Q e o y h b → DivisorRead Q e o x i a →
    Within Q e o b a ∧ ((¬ SameRow Q j o) → SameRow Q b a → SameRow Q q p))
    ?_ ?_ y x h b i a first second scan other
  · intro j jo y x h b i a qy px left right
    have ye := (rpow_zero_iff w (cd_axis w hq.1) jo).mp qy
    have xe := (rpow_zero_iff w (cd_axis w hp.1) jo).mp px
    have ba := (divisor_read_unique w left right (am_trans ye (am_rev xe))).2
    exact ⟨⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ba⟩,fun nj _ => (nj jo).elim⟩
  intro k j hk ih kj y x h b i a qy px left right
  obtain ⟨m,_,qm,_⟩ := rpow_total w (cd_axis w hq.1) hk
  obtain ⟨n,_,pn,_⟩ := rpow_total w (cd_axis w hp.1) hk
  obtain ⟨hm,nm⟩ := tally_input w ((multiplicity_power w hq qm q).1 am_refl)
  obtain ⟨hn,nn⟩ := tally_input w ((multiplicity_power w hp pn p).1 am_refl)
  obtain ⟨c,u,prev,_,hu,_⟩ := divisor_read_exists w hm nm
  obtain ⟨d,v,prior,_,_,_⟩ := divisor_read_exists w hn nn
  have uv := (ih m n c u d v qm pn prev prior).1
  obtain ⟨r,qu,re⟩ := op_recurrence w hq qy (free q hq)
    (am_one_right w (cd_axis w (count_read_counts w left.2).1))
    ((rpow_step w qm kj).mp qy) unit prev left
  obtain ⟨s,pv,se⟩ := op_recurrence w hp px (free p hp)
    (am_one_right w (cd_axis w (count_read_counts w right.2).1))
    ((rpow_step w pn kj).mp px) unit prior right
  obtain ⟨t,_,pu⟩ := cd_mul w hp.1 hu
  have uq := aq_comm w qu (cd_axis w hu)
  have up := aq_comm w pu (cd_axis w hu)
  have rt := op_within_mul w hu qp uq up
  have ts := op_within_mul w hp.1 uv pu pv
  refine ⟨(op_shift w (an_swap w re) (an_swap w se)).mpr (within_trans w rt ts),?_⟩
  intro _ ba
  have sr := am_rev (rc_injective w re se ba)
  have tr := within_trans w ts (show Within Q e o s r from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr sr⟩)
  exact (am_cancel w (divisor_prefix_live w hm prev.2 nm).2 uq up).mpr (count_bound_antisymm w rt tr)

/-- For a positive exponent the common reading determines the
    prime base up to row agreement. -/
theorem op_exact_base (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (hp : CountPrime Q e o p) (nj : ¬ SameRow Q j o)
    (first : rpow_at Q e o q j y) (second : rpow_at Q e o p k x)
    (scan : DivisorRead Q e o y h b) (other : DivisorRead Q e o x i a)
    (jk : SameRow Q j k) (ba : SameRow Q b a) : SameRow Q q p := by
  have aligned := rpow_move w second am_refl (am_rev jk) am_refl
  rcases rc_distance w hq.1 hp.1 with ⟨v,hv,qv|pv⟩
  · exact (op_exact_monotone w hq hp ⟨v,hv,qv⟩ first aligned scan other).2 nj ba
  exact am_rev ((op_exact_monotone w hp hq ⟨v,hv,pv⟩ aligned first other scan).2 nj (am_rev ba))

#print axioms op_exact_monotone
#print axioms op_exact_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
