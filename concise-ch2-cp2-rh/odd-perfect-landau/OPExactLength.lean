import OPOffQuadratic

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

/-- If a prime power reads exactly a prime, every nonunit divisor
    of its length gives the same reading. The geometric identity
    then gives the same next power, whose tally fixes the length. -/
theorem op_exact_length (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y h b) (hr : CountPrime Q e o r)
    (br : SameRow Q b r) (je : IntrinsicSum Q j e s) : CountPrime Q e o s := by
  have hj := rpow_count full
  have ns := roc_live w hj je
  have nj : ¬ SameRow Q j o := by
    intro jo
    have ye := rpow_congr w full (rpow_zero (cd_axis w hq.1)) am_refl jo
    exact hr.2.2.1 (am_trans (am_rev br)
      (divisor_read_unique w power (readings_unit w).1 ye).2)
  have ne : ¬ SameRow Q s e := fun se => nj (rc_injective w je
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 se)
  refine ⟨rc_succ hj je,ns,ne,?_⟩
  intro i m hi hm im
  rcases hs_row_cases w i e with ie|nonunit
  · exact .inl ie
  have ni : ¬ SameRow Q i o := fun io => ns ((am_zero w im).mpr (.inl io))
  obtain ⟨l,hl,le⟩ := (rc_cases hi).resolve_left ni
  have nl : ¬ SameRow Q l o := fun lo =>
    nonunit (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hq.1) hl
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hq short q).1 am_refl)
  obtain ⟨c,u,scan,_,hu,_⟩ := divisor_read_exists w hx nx
  have ub := op_length_dvd w hq short scan full power le je ⟨m,hm,im⟩
  have ur := cd_move w ub am_refl br
  have ru := op_donor_power_hit w hr (rpow_one w (cd_axis w hr.1)) hq short scan nl ur
  have same := am_trans (cd_antisymm w ur ru) (am_rev br)
  obtain ⟨d,hd,de⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨t,_,du⟩ := cd_mul w hd hu
  obtain ⟨k,_,qx⟩ := cd_mul w hq.1 hx
  obtain ⟨v,_,qy⟩ := cd_mul w hq.1 (count_read_counts w power.2).1
  have db := am_move w du am_refl same am_refl
  have vk := (an_group w).single (op_geometric w hq full power de qy db)
    (op_geometric w hq short scan de qx du)
  have qs := rpow_move w (rpow_succ full je qy) am_refl am_refl vk
  have si := tally_unique w (hit_weight w q) ((multiplicity_power w hq qs q).1 am_refl)
    ((multiplicity_power w hq (rpow_succ short le qx) q).1 am_refl)
  exact .inr ((am_cancel w ni im (am_one_right w (cd_axis w hi))).mpr si)

#print axioms op_exact_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
