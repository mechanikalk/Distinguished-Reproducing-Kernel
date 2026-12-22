import OPCellCollect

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

variable {G : X → X → Prop} {L W : X}

/-- The bound on twice the divisor puts every one of its prime
    powers within the same range, even for a repeated factor. -/
theorem op_cell_absorb (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (odd : ¬ CountDvd Q e o d n) (hq : rc_count Q e o q) (qn : CountDvd Q e o q n)
    (qq : IntrinsicSum Q q q u) (qL : Within Q e o u L)
    (dl : am_mul Q e o d L z) (pow : rpow_at Q e o q z y) : CountDvd Q e o y W := by
  have nq : ¬ SameRow Q q o := fun qo => odd (cd_trans w (cd_zero w (rc_succ (count_one w) two) qo) qn)
  refine op_cell_collect w two hm nm run hW nW hx xx ae odd hq qn ?_ dl pow
  intro r i b s hr _ rb bq bb
  have bq' := divisor_within w (op_period_power_count w hr.1 rb) nq bq
  exact within_trans w (op_limit_add w bq' bq' bb qq) qL

/-- Every nonunit odd divisor of a return is at least five. -/
theorem op_cell_five (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (hq : rc_count Q e o q) (odd : ¬ CountDvd Q e o d q)
    (root : TurnRoot Q e o q) (ne : ¬ SameRow Q q e) : Within Q e o h q := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
  have qe := op_odd_divisor_class w two three four hq odd root
  obtain ⟨i,r,hi,li,re⟩ := (count_class_quotient w hl (roc_live w ht four) (count_one w) el).mp qe
  have nr : ¬ SameRow Q r o := fun ro => ne (am_rev ((rc_add_zero w ro).mp (an_swap w re)))
  exact (op_shift w (an_swap w five) (an_swap w re)).mpr (divisor_within w hl nr ⟨i,hi,li⟩)

/-- From h ≤ q and twice pq ≤ hL, cancel h to bound twice p. -/
theorem op_cell_window (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (hL : rc_count Q e o L)
    (hp : rc_count Q e o p) (low : Within Q e o h q) (pq : am_mul Q e o p q n)
    (nn : IntrinsicSum Q n n u) (gl : am_mul Q e o h L v) (high : Within Q e o u v)
    (pp : IntrinsicSum Q p p b) : Within Q e o b L := by
  obtain ⟨j,_,ph⟩ := cd_mul w hp hh
  have jn := op_within_mul w hp low ph pq
  obtain ⟨i,_,hb⟩ := cd_mul w hh (count_add w hp hp pp)
  have hj := aq_comm w ph (cd_axis w hh)
  exact op_limit_cancel w hh nh (count_add w hp hp pp) hL hb gl
    (within_trans w (op_limit_add w jn jn (ag_distrib w pp hj hj hb) nn) high)

#print axioms op_cell_absorb
#print axioms op_cell_five
#print axioms op_cell_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
