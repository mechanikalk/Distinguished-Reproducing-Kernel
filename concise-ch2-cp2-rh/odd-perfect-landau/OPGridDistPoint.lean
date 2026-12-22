import OPGridFace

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

/-- A point is the quotient and remainder of the same index. -/
def OPGridPoint (Q : X → X → Prop) (e o m i a b : X) : Prop :=
  CountDivision Q e o m i a b

theorem op_grid_point_exists (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hi : rc_count Q e o i) :
    ∃ a b, OPGridPoint Q e o m i a b :=
  residue_exists w hi hm nm

/-- The upper bound on the index supplies the same bound
    on the quotient as the division gives on the remainder. -/
theorem op_grid_point_small (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m l)
    (il : Smaller Q e o i l) (point : OPGridPoint Q e o m i a b) :
    Smaller Q e o a m ∧ Smaller Q e o b m := by
  obtain ⟨ha,hb,bm,p,ma,pb⟩ := point
  exact ⟨(op_bound w hm ha).resolve_left (fun ma' => read_no_back w il
    (within_trans w (op_within_mul w hm ma' mm ma) ⟨b,hb,pb⟩)),bm⟩

theorem op_grid_point_move (w : rw_marked Q e o f M D P)
    (point : OPGridPoint Q e o m i a b) (ij : SameRow Q i j) :
    OPGridPoint Q e o m j a b := by
  obtain ⟨ha,hb,bm,p,ma,pb⟩ := point
  exact ⟨ha,hb,bm,p,ma,(ag_rows w am_refl am_refl ij).mp pb⟩

/-- Every name of the same input gives the same two digit rows. -/
theorem op_grid_point_unique (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (ij : SameRow Q i j)
    (left : OPGridPoint Q e o m i a b) (right : OPGridPoint Q e o m j c d) :
    SameRow Q a c ∧ SameRow Q b d :=
  residue_unique w hm (op_grid_point_move w left ij) right

/-- Reading the two rows back determines the index. -/
theorem op_grid_point_same (w : rw_marked Q e o f M D P)
    (left : OPGridPoint Q e o m i a b) (right : OPGridPoint Q e o m j c d)
    (ac : SameRow Q a c) (bd : SameRow Q b d) : SameRow Q i j := by
  obtain ⟨p,ma,pb⟩ := left.2.2.2
  obtain ⟨q,mc,qd⟩ := right.2.2.2
  have pq := am_congr w ma mc am_refl ac
  exact (an_group w).single ((ag_rows w pq bd am_refl).mp pb) qd

#print axioms OPGridPoint
#print axioms op_grid_point_exists
#print axioms op_grid_point_small
#print axioms op_grid_point_move
#print axioms op_grid_point_unique
#print axioms op_grid_point_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
