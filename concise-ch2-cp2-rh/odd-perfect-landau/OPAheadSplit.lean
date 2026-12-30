import OPClosePath

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- A composite norm has a prime factor at most y. Its cofactor
    exceeds y since their product is one step above y squared. -/
theorem op_ahead_split (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (no : ¬ CountPrime Q e o n) :
    ∃ q p, CountPrime Q e o q ∧ rc_count Q e o p ∧ Within Q e o q y ∧
      Smaller Q e o y p ∧ am_mul Q e o q p n := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨z,yi⟩ := (an_group w).reversible.toProbeSum.total y i
  obtain ⟨q,p,_,_,hq,qy,hp,_,qp,_⟩ := (op_dichotomy w hi hy ny yy ce yi).resolve_left no
  refine ⟨q,p,hq,hp,qy,?_,qp⟩
  apply (op_bound w hp hy).resolve_left
  intro py
  obtain ⟨v,_,qv⟩ := cd_mul w hq.1 hy
  have nv := op_within_mul w hq.1 py qp qv
  have vc := op_within_mul w hy qy (aq_comm w qv (cd_axis w hy)) yy
  exact read_no_back w ⟨e,count_one w,am_one_live w,ce⟩ (within_trans w nv vc)

#print axioms op_ahead_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
