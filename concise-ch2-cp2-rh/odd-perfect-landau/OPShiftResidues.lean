import OPShiftFactor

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

/-- Every divisor of the step count preserves the input and its
    norm modulo that divisor. The new cofactor has unit residue. -/
theorem op_shift_residues (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (hl : rc_count Q e o l) (pl : am_mul Q e o p l h) (xh : IntrinsicSum Q x h y)
    (yy : am_mul Q e o y y b) (be : IntrinsicSum Q b e n)
    (xy : IntrinsicSum Q x y c) (lc : am_mul Q e o l c v) (ve : IntrinsicSum Q v e t)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dl : CountDvd Q e o d l) :
    CongruentCount Q e o d x y ∧ CongruentCount Q e o d p n ∧
      CongruentCount Q e o d t e ∧ (CountDvd Q e o d p ↔ CountDvd Q e o d n) := by
  have hp := rc_succ (count_mul w hx hx xx) ae
  obtain ⟨i,hi,di⟩ := cd_trans w dl (show CountDvd Q e o l h from ⟨p,hp,aq_comm w pl (cd_axis w hl)⟩)
  have same := residue_add_multiple w hx hd nd hi di xh
  have pn := residue_add_right w hd nd (residue_mul w hd nd same same xx yy) (count_one w) ae be
  have hc := count_add w hx (count_add w hx (count_mul w hp hl pl) xh) xy
  obtain ⟨j,hj,dj⟩ := cd_trans w dl (show CountDvd Q e o l v from ⟨c,hc,lc⟩)
  exact ⟨same,pn,residue_symm (residue_add_multiple w (count_one w) hd nd hj dj (an_swap w ve)),
    residue_dvd_transport w hd pn,residue_dvd_transport w hd (residue_symm pn)⟩

#print axioms op_shift_residues
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
