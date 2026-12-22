import OPSeptRepeat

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

/-- The two complementary readings force the remaining reading
    to be at most twice its input. -/
theorem op_sept_residual {S : X} (w : rw_marked Q e o f M D P)
    (hS : CountPrime Q e o S) (first : DivisorRead Q e o a h b)
    (sb : am_mul Q e o S b z) (mm : IntrinsicSum Q m m z)
    (sa : am_mul Q e o S a u) (second : DivisorRead Q e o r i x)
    (rv : am_mul Q e o r v m) (xs : am_mul Q e o x s u)
    (hv : rc_count Q e o v) (hs : rc_count Q e o s)
    (vv : IntrinsicSum Q v v t) : Within Q e o s t := by
  have hr := (count_read_counts w second.2).1
  obtain ⟨j,_,rs⟩ := cd_mul w hr hs
  obtain ⟨y,_,rt⟩ := cd_mul w hr (count_add w hv hv vv)
  have rz := am_move w rt am_refl am_refl ((an_group w).single (ag_distrib w vv rv rv rt) mm)
  exact op_limit_cancel w hr second.1 hs (count_add w hv hv vv) rs rz
    (op_target_bound w hs (op_sum_bound w second) rs xs
      (op_within_mul w hS.1 (op_sum_bound w first) sa sb))

/-- Combining the gap with the residual comparison gives m ≤ 4pv². -/
theorem op_sept_cap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : rc_count Q e o p) (hv : rc_count Q e o v) (rv : am_mul Q e o r v m)
    (sv : Within Q e o s b) (vb : IntrinsicSum Q v v b) (ps : am_mul Q e o p s x)
    (xx : IntrinsicSum Q x x q) (rq : Within Q e o r q)
    (vv : am_mul Q e o v v c) (pc : am_mul Q e o p c y) (ly : am_mul Q e o l y z) :
    Within Q e o m z := by
  obtain ⟨i,hi,pv⟩ := cd_mul w hp hv
  obtain ⟨a,ha,pb⟩ := cd_mul w hp (count_add w hv hv vb)
  have ii := ag_distrib w vb pv pv pb
  have xa := op_within_mul w hp sv ps pb
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  obtain ⟨u,hu,li⟩ := cd_mul w hl hi
  have aa := ad_right w (an_group w) ((ri_double w two).mp (op_four w two three four))
    ((ri_double w two).mpr ii) ((ri_double w two).mpr ii) li
  have iy := am_compose w pv vv pc
  exact op_target_bound w hv (within_trans w rq (op_limit_add w xa xa xx aa)) rv
    (am_compose w li iy ly) ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩

#print axioms op_sept_residual
#print axioms op_sept_cap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
