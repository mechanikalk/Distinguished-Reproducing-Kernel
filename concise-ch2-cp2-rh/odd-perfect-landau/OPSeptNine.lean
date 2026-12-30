import OPSeptMultiplier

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

/-- Eight would put a second copy of two in the total sum. -/
theorem op_sept_nine {F S T U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S)
    (eight : IntrinsicSum Q S e T) (nine : IntrinsicSum Q T e U)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Within Q e o U v := by
  obtain ⟨i,hi,ni,si⟩ := op_sept_multiplier w two three four five seven
    read odd perfect hp pow pa base am free hv av
  obtain ⟨q,hq,qe⟩ := (rc_cases hi).resolve_left ni
  have tq := an_swap w (az_rotate w qe (an_swap w eight) (an_swap w si))
  have miss := (op_multiplier_five w two three four five read odd perfect hp pow base am free hv av).2
  have dl := (ri_double w two).mpr (az_rotate w (an_swap w seven) four eight)
  have nq : ¬ SameRow Q q o := by
    intro qo
    have tv := (rc_add_zero w qo).mp tq
    have lf := aq_comm w dl (cd_axis w (rc_succ (rc_succ (rc_succ (count_one w) two) three) four))
    exact miss ⟨d,rc_succ (count_one w) two,am_move w lf am_refl am_refl tv⟩
  obtain ⟨r,hr,re⟩ := (rc_cases hq).resolve_left nq
  exact ⟨r,hr,an_swap w (az_rotate w re (an_swap w nine) (an_swap w tq))⟩

#print axioms op_sept_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
