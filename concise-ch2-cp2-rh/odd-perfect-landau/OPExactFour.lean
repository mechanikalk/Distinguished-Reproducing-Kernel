import OPSquareExcluded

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

/-- Every exact donor in the two-base case contributes at
    a prime length at least five. Even its fourth power lies
    strictly below the common sum. -/
theorem op_exact_four (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d x) (ord : ¬ CountDvd Q e o d r)
    (pair : OPTwoDonors Q e o r x) (hq : CountPrime Q e o q) (qx : CountDvd Q e o q x)
    (full : rpow_at Q e o q j y) (power : DivisorRead Q e o y h b)
    (br : SameRow Q b r) (je : IntrinsicSum Q j e s) (q4 : rpow_at Q e o q l z) :
    CountPrime Q e o s ∧ Within Q e o l j ∧ Smaller Q e o z r := by
  have one := count_one w
  have hd := rc_succ one two
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq qx)
  have miss := op_exact_no_two w two hr odd pair hq qx full power br
  obtain ⟨a,_,ha,na,da,_⟩ := op_exact_half w two hr ord hq oq full power br
  have ae : ¬ SameRow Q a e := fun eq =>
    miss (am_congr w da (am_one_right w (cd_axis w hd)) am_refl eq)
  obtain ⟨m,hm,me⟩ := (rc_cases ha).resolve_left na
  have nm : ¬ SameRow Q m o := fun mo => ae (am_rev ((rc_add_zero w mo).mp (an_swap w me)))
  obtain ⟨n,hn,ne⟩ := (rc_cases hm).resolve_left nm
  have low := (op_shift w (an_swap w two) (an_swap w me)).mpr
    (show Within Q e o e m from ⟨n,hn,an_swap w ne⟩)
  have lj := op_within_mul w hd low (op_four w two three four) da
  obtain ⟨k,hk,lk⟩ := id lj
  obtain ⟨c,_,qk,_⟩ := rpow_total w (cd_axis w hq.1) hk
  have hy := (count_read_counts w power.2).1
  have hz := op_period_power_count w hq.1 q4
  have zy := divisor_within w hz power.1
    (show CountDvd Q e o z y from ⟨c,op_period_power_count w hq.1 qk,(rpow_add_iff w q4 qk lk).mp full⟩)
  have free : ¬ CountDvd Q e o q e := by
    rintro ⟨i,hi,qi⟩
    exact hq.2.2.1 (factor_one w hq.1 hi qi).1
  have qb := (op_chain_product w hq full free (am_one_right w (cd_axis w hy))
    power (readings_unit w).1 power).1
  have nj := aq_live w da (roc_live w one two) na
  have qy := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
  refine ⟨op_exact_length w hq full power hr br je,lj,?_⟩
  apply (op_bound w hr.1 hz).resolve_left
  intro rz
  have by' := within_trans w (show Within Q e o b r from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr br⟩) (within_trans w rz zy)
  exact qb (cd_move w qy am_refl (count_bound_antisymm w (op_sum_bound w power) by'))

#print axioms op_exact_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
