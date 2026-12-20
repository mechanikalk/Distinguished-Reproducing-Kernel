import OPNotThreePower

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

/-- Every multiplier in the full-power comparison reaches four. -/
theorem op_multiplier_four (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (hv : rc_count Q e o v) (av : am_mul Q e o a v u) : Within Q e o l v := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  obtain ⟨y,hy,ty⟩ := op_multiplier_three w two three four read odd perfect hp pow base am free hv av
  have ny : ¬ SameRow Q y o := by
    intro yo
    have tv := (rc_add_zero w yo).mp ty
    have at' := am_move w av am_refl (am_rev tv) am_refl
    exact op_not_three_power w two three four read odd perfect hp pow base am free
      (aq_comm w at' (cd_axis w ht))
  obtain ⟨b,hb,be⟩ := (rc_cases hy).resolve_left ny
  exact ⟨b,hb,an_swap w (az_rotate w be (an_swap w four) (an_swap w ty))⟩

/-- Every multiplier in the full-power comparison reaches five and avoids multiples of four. -/
theorem op_multiplier_five (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (hv : rc_count Q e o v) (av : am_mul Q e o a v u) : Within Q e o g v ∧ ¬ CountDvd Q e o l v := by
  have hd := rc_succ (count_one w) two
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨h,b,power,_,hb,_⟩ := divisor_read_exists w ha na
  have hu := (count_read_counts w base.2).2.2
  have bu := (op_chain_product w hp pow free am power base read).2
  have vs := cd_trans w (show CountDvd Q e o v u from ⟨a,ha,aq_comm w av (cd_axis w hv)⟩)
    ⟨b,hb,aq_comm w bu (cd_axis w hu)⟩
  have miss : ¬ CountDvd Q e o l v := fun lv =>
    odd (op_unscale w (roc_live w (count_one w) two) hd (op_four w two three four)
      ((ri_double w two).mpr perfect) (cd_trans w lv vs))
  obtain ⟨y,hy,ly⟩ := op_multiplier_four w two three four read odd perfect hp pow base am free hv av
  have ny : ¬ SameRow Q y o := fun yo => miss
    (cd_move w (cd_self w hv) (am_rev ((rc_add_zero w yo).mp ly)) am_refl)
  obtain ⟨r,hr,re⟩ := (rc_cases hy).resolve_left ny
  exact ⟨⟨r,hr,an_swap w (az_rotate w re (an_swap w five) (an_swap w ly))⟩,miss⟩

#print axioms op_multiplier_four
#print axioms op_multiplier_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
