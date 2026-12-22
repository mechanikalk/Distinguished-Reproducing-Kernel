import OPTowerTotal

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


/-- Removing twice q preserves evenness and the shared divisor q.
    When the remaining square is at most twice q, its successor is
    an odd multiple of q strictly below three copies of q. -/
theorem op_near_parents (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q)
    (ht : rc_count Q e o t) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n) (qn : CountDvd Q e o q n)
    (dq : am_mul Q e o d q j) (plus : IntrinsicSum Q j t y)
    (tt : am_mul Q e o t t b) (small : Within Q e o b j) (te : IntrinsicSum Q b e s) :
    CountDvd Q e o d t ∧ SameRow Q s q := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have dt := cd_diff w hd ht ⟨q,hq.1,dq⟩ dy plus
  have qs := (op_shift_pattern w ht tt te (an_swap w plus) yy ce hq.1 hq.2.1
    ⟨d,hd,aq_comm w dq (cd_axis w hq.1)⟩).mpr qn
  have odd : ¬ CountDvd Q e o d s := fun ds =>
    am_one_live w (rc_injective w two (law.reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w ht dt tt te).1 d hd (cd_self w hd) ds))
  refine ⟨dt,(hs_row_cases w s q).resolve_right ?_⟩
  intro ne
  obtain ⟨u,three⟩ := add d e
  obtain ⟨v,_,uq⟩ := cd_mul w (rc_succ hd three) hq.1
  obtain ⟨z,je⟩ := add j e
  have vs := op_odd_multiple w two three hq.1 odd qs ne uq
  have sz := (op_shift w (an_swap w te) (an_swap w je)).mpr small
  have jq := ad_right w law three dq am_one_left uq
  have qe := (op_shift w jq je).mp (within_trans w vs sz)
  exact hq.2.2.1 (count_bound_antisymm w qe (divisor_within w one hq.2.1 ⟨q,hq.1,am_one_left⟩))

#print axioms op_near_parents
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
