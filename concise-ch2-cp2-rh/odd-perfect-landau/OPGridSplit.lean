import OPGridSplitOdd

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

/-- Separate the full power of two. The remaining prime steps split
    between those missing every column return and those dividing a
    square plus one. Each prime in the latter part is at least five. -/
theorem op_grid_split (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) :
    ∃ A B V j u, OPSilent Q e o A ∧ CountMultiplicity Q e o d x j ∧ rpow_at Q e o d j B ∧
      rc_count Q e o B ∧ (¬ SameRow Q B o) ∧ rc_count Q e o V ∧ (¬ SameRow Q V o) ∧
      am_mul Q e o A B u ∧ am_mul Q e o u V x ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p V → TurnRoot Q e o p ∧ Within Q e o h p := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  obtain ⟨j,B,y,tj,pow,hy,ny,by',odd⟩ := op_strip w pd hx nx
  obtain ⟨hB,nB⟩ := tally_input w ((multiplicity_power w pd pow d).1 am_refl)
  obtain ⟨A,V,ha,hV,nV,av,all⟩ := op_grid_split_odd w two three four hy ny odd
  obtain ⟨u,_,ba⟩ := cd_mul w hB ha.1
  refine ⟨A,B,V,j,u,ha,tj,pow,hB,nB,hV,nV,aq_comm w ba (cd_axis w ha.1),
    am_compose w ba av by',?_⟩
  intro p hp pv
  have pe := all p hp pv
  have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
  obtain ⟨i,r,hi,li,re⟩ := (count_class_quotient w hl nl (count_one w) el).mp pe
  have nr : ¬ SameRow Q r o := fun ro =>
    hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w re)))
  have lr := divisor_within w hl nr ⟨i,hi,li⟩
  exact ⟨(count_prime_root_iff w hp two three four).mpr (.inr pe),
    (op_shift w (an_swap w five) (an_swap w re)).mpr lr⟩

#print axioms op_grid_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
