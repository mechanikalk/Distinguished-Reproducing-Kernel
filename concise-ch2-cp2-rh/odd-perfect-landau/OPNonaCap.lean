import OPNonaSide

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

/-- Transfer the bounds on both bases to the original count.
    The larger base is bounded by G, and the smaller square
    by that larger base. -/
theorem op_nona_cap {Y H G C J K T : X} (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : CountPrime Q e o y) (hg : rc_count Q e o G) (hc : rc_count Q e o C)
    (xy : Within Q e o x y) (yy : am_mul Q e o y y Y) (yg : Within Q e o y G)
    (xY : am_mul Q e o x Y r) (rc : am_mul Q e o r C m) (ch : Within Q e o C H)
    (gg : am_mul Q e o G G J) (jg : am_mul Q e o J G K) (kh : am_mul Q e o K H T) :
    Within Q e o m T := by
  have yy' := op_mul_limits w hg hy.1 yg yg yy gg
  have hy' := count_mul w hy.1 hy.1 yy
  have rk := op_mul_limits w (count_mul w hg hg gg) hx yy' (within_trans w xy yg)
    (aq_comm w xY (cd_axis w hy')) jg
  exact op_mul_limits w (count_mul w (count_mul w hg hg gg) hg jg) hc rk ch rc kh

#print axioms op_nona_cap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
