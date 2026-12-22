import OPTrioBound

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


/-- Original marks alone fix a search limit. Even if we only know
    the avoidance comparisons below H, we get a complete decision. -/
theorem op_trio_marks {S : X → Prop} {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S H v)
    (dh : Within Q e o d H)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q)
    (avoid : ∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b S i) :
    ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPTrioWindow Q e o d v S) ∧
    ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPTrioWindow Q e o d v S) := by
  rcases (op_nest_sharp w two prod pick).mp avoid with unit|apart
  · exact ⟨⟨op_trio_miss w,fun _ => unit⟩,.inl unit⟩
  refine op_trio_range w two prod dh (op_row_counts w prod).2 pick apart ?_
  intro m _ first _ _
  obtain ⟨y,hy,ny,yv,pass⟩ := op_trio_bound w two prod pick first.2.2.1
  exact within_trans w (first.2.2.2 y hy ny pass) yv

/-- The existing unbounded selection attains all the premises at
    once, with repeated readings. No unit assumption enters. -/
theorem op_trio_gather {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (hH : rc_count Q e o H) (dh : Within Q e o d H) :
    ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q) ∧
      (∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b S i) ∧
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPTrioWindow Q e o d v S) ∧
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPTrioWindow Q e o d v S) := by
  have nH : ¬ SameRow Q H o := by
    intro ho
    obtain ⟨i,hi,di⟩ := dh
    exact roc_live w (count_one w) two (ro_proper w
      (roc_nonnegative w (rc_succ (count_one w) two)) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl ho).mp di)).1
  obtain ⟨S,v,prod,all,avoid⟩ := op_nest_almost w two three four hb hH nH
  refine ⟨S,v,prod,all,avoid,op_trio_marks w two prod dh ?_ avoid⟩
  intro p sp
  obtain ⟨q,echo⟩ := all p sp
  exact ⟨q,echo.1⟩

#print axioms op_trio_marks
#print axioms op_trio_gather
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
