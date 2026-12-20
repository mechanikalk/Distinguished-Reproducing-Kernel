import OPNotDoublePower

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

/-- Every multiplier in the full-power comparison reaches three. -/
theorem op_multiplier_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (hv : rc_count Q e o v) (av : am_mul Q e o a v u) : Within Q e o t v := by
  have hm := (count_read_counts w base.2).1
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have nv : ¬ SameRow Q v o := fun vo =>
    (divisor_prefix_live w hm base.2 base.1).2 ((am_zero w av).mpr (.inr vo))
  have ne : ¬ SameRow Q v e := fun ve => op_not_equal_power w two three four read odd perfect
    hp pow base am free (am_congr w av (am_one_right w (cd_axis w ha)) am_refl ve)
  obtain ⟨y,hy,dy⟩ := op_twice w (count_one w) nv ⟨v,hv,am_one_left⟩ ne two
  have ny : ¬ SameRow Q y o := by
    intro yo
    have dv := (rc_add_zero w yo).mp dy
    have ad := am_move w av am_refl (am_rev dv) am_refl
    exact op_not_double_power w two three four read odd perfect hp pow base am free
      (ag_distrib w two (am_one_right w (cd_axis w ha)) (am_one_right w (cd_axis w ha)) ad)
  obtain ⟨b,hb,be⟩ := (rc_cases hy).resolve_left ny
  exact ⟨b,hb,an_swap w (az_rotate w be (an_swap w three) (an_swap w dy))⟩

/-- A nonunit full power times three is below twice its complement. -/
theorem op_three_full (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (hm : rc_count Q e o m) (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (ta : am_mul Q e o t a y) (mm : IntrinsicSum Q m m z) : Smaller Q e o y z := by
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have miss := ((op_missing_double w two hp pow hm mm am pa free).mp odd).2
  obtain ⟨v,g,x,gcd,av,hg,ug,pg,xv⟩ :=
    (op_completion w hp pow base am read mm miss).mp perfect
  have ng := op_reduced_gap w hp pa miss gcd.1 av ug pg xv
  have tv := op_multiplier_three w two three four read odd perfect hp pow base am free gcd.1 av
  have ht := rc_succ (rc_succ (count_one w) two) three
  have yu := op_within_mul w ha tv (aq_comm w ta (cd_axis w ha)) av
  exact (op_bound w (count_add w hm hm mm) (count_mul w ht ha ta)).resolve_left
    (fun zy => read_no_back w (show Smaller Q e o u z from ⟨g,hg,ng,ug⟩) (within_trans w zy yu))

#print axioms op_multiplier_three
#print axioms op_three_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
