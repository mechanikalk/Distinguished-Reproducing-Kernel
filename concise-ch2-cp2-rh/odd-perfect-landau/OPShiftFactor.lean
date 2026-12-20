import OPClassConflict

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

/-- A shift by l copies of the original norm p leaves the exact
    cofactor 1 + l(x+y) in the new norm. -/
theorem op_shift_factor (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (hl : rc_count Q e o l) (pl : am_mul Q e o p l h) (xh : IntrinsicSum Q x h y)
    (yy : am_mul Q e o y y b) (be : IntrinsicSum Q b e n)
    (xy : IntrinsicSum Q x y c) (lc : am_mul Q e o l c v)
    (ve : IntrinsicSum Q v e t) : am_mul Q e o p t n := by
  have hp := rc_succ (count_mul w hx hx xx) ae
  have hh := count_mul w hp hl pl
  have hy := count_add w hx hh xh
  obtain ⟨i,_,xi⟩ := cd_mul w hx hy
  obtain ⟨j,_,xj⟩ := cd_mul w hx hh
  obtain ⟨k,_,yk⟩ := cd_mul w hy hh
  obtain ⟨u,_,cu⟩ := cd_mul w (count_add w hx hy xy) hh
  have aj := ag_distrib w xh xx xj xi
  have ik := ag_distrib w xh (aq_comm w xi (cd_axis w hy)) yk yy
  have jk := ad_right w (an_group w) xy xj yk cu
  have pu := bezout_translate w (az_rotate w aj jk ik) (an_swap w ae) (an_swap w be)
  have pv := op_reassociate w pl lc (aq_comm w cu (cd_axis w hh))
  obtain ⟨z,pt,_⟩ := am_total w (cd_axis w hp) t
  have up := ag_distrib w ve pv (am_one_right w (cd_axis w hp)) pt
  exact am_move w pt am_refl am_refl ((an_group w).single up (an_swap w pu))

#print axioms op_shift_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
