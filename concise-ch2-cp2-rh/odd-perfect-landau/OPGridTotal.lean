import OPGridTransfer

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

/-- Each of the two readings forces at least hL ordered pairs.
    Their powers divide one product, even where the pairs agree. -/
theorem op_grid_total {G : X → X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o p d)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r g)
    (ge : IntrinsicSum Q g e n) (root : CountDvd Q e o p n)
    (run : OPGridRun Q e o (OPGridDist Q e o m) l G v)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e c)
    (pc : am_mul Q e o p c y) (cl : Within Q e o y l)
    (dl : am_mul Q e o d l t) (du : am_mul Q e o t h i)
    (pi : rpow_at Q e o p i u) : CountDvd Q e o u v := by
  obtain ⟨H,J,a,b,left,right,pow⟩ := op_grid_transfer w two hm nm hp odd hr rr ge root run
  have hl := (op_grid_counts w left).2.1
  obtain ⟨x,_,hx⟩ := cd_mul w hh hl
  have dx := op_reassociate w dl (aq_comm w hx (cd_axis w hl)) du
  exact op_grid_power_end w hp.1 pow (op_grid_lower w left hh he pc cl hx)
    (op_grid_lower w right hh he pc cl hx) ((ri_double w two).mp dx) pi

#print axioms op_grid_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
