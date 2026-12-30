import OPIsolateFew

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

/-- Putting back one full power adds just one prime row.
    Count a subfamily by comparing it with the full product
    restored from the complementary reading. -/
theorem op_tail_restore {j' : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n) (pow : rpow_at Q e o p k a)
    (hm : rc_count Q e o m) (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (base : DivisorRead Q e o m l u) (few : OPFew Q e o m j)
    (hj : rc_count Q e o j) (je : IntrinsicSum Q j e j') : OPFew Q e o n j' := by
  obtain ⟨i,y,rest⟩ := op_tail_rows w base
  obtain ⟨x,ix⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨z,_,py⟩ := cd_mul w hp.1 (op_row_counts w rest).2
  have ha := op_period_power_count w hp.1 pow
  have mn : CountDvd Q e o m n := ⟨a,ha,aq_comm w am (cd_axis w hm)⟩
  have full : OPRowProduct Q e o (fun q => CountPrime Q e o q ∧ CountDvd Q e o q n) x z := by
    refine op_row_push hp.1 ⟨hp,pn⟩ ?_ rest ix py
    intro q
    constructor
    · rintro ⟨hq,qm⟩
      exact ⟨⟨hq,cd_trans w qm mn⟩,fun qp => free (cd_move w qm qp am_refl)⟩
    rintro ⟨⟨hq,qn⟩,diff⟩
    have miss := (multiplicity_power w hp pow q).2 (fun pq => diff (am_rev pq))
    exact ⟨hq,(count_euclid w hq ha hm am qn).resolve_left
      (fun qa => (multiplicity_support w hq miss).mp qa am_refl)⟩
  have bound := (op_shift w (an_swap w ix) (an_swap w je)).mpr
    (few.2 _ i y rest (fun _ hit => hit))
  exact ⟨rc_succ hj je,fun _ _ _ rows all => within_trans w (op_tail_subset w rows full all) bound⟩

/-- If the residual multiplier is one there is nothing left
    to remove. The original reading already gives the pure power. -/
theorem op_pure_tail_unit (w : rw_marked Q e o f M D P)
    (pow : rpow_at Q e o r k a) (base : DivisorRead Q e o m c s)
    (av : am_mul Q e o a v s) (hv : rc_count Q e o v) (ve : SameRow Q v e)
    (ht : rc_count Q e o t) (sum : IntrinsicSum Q h t g) (many : ¬ OPFew Q e o m g) :
    ∃ C l U i, CountDvd Q e o C m ∧ DivisorRead Q e o C l U ∧ CountDvd Q e o U a ∧
      rpow_at Q e o r i U ∧ ¬ OPFew Q e o C h := by
  obtain ⟨hm,_,hs⟩ := count_read_counts w base.2
  have sa := am_congr w (aq_comm w av (cd_axis w hv)) am_one_left ve am_refl
  refine ⟨m,c,s,k,cd_self w hm,base,cd_move w (cd_self w hs) am_refl sa,
    rpow_move w pow am_refl am_refl (am_rev sa),?_⟩
  intro few
  exact many ⟨count_add w few.1 ht sum,fun S i y rows all =>
    within_trans w (few.2 S i y rows all) ⟨t,ht,sum⟩⟩

#print axioms op_tail_restore
#print axioms op_pure_tail_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
