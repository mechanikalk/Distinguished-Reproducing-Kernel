import OPDoubleBandUnbounded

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

/-- No prime of the whole earlier product exceeds the norm of any
    later input at or beyond its last input. -/
theorem op_double_band_low (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (prod : OPBatch Q e o d o n u)
    (dz : am_mul Q e o d n z) (hk : rc_count Q e o k) (zk : Within Q e o z k)
    (kk : am_mul Q e o k k a) (ae : IntrinsicSum Q a e m)
    (hp : CountPrime Q e o p) (pu : CountDvd Q e o p u) : Within Q e o p m := by
  obtain ⟨j,r,x,c,s,band,dj,ox,xx,ce,ps⟩ := op_batch_hit w hd (rc_null am_refl) prod hp pu
  have dx := am_move w dj am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w ox))
  have hx := count_mul w hd band.1 dx
  have xk := within_trans w (op_within_mul w hd band.2.2 dx dz) zk
  have ca := op_double_band_square w hx hk xk xx kk
  exact within_trans w (divisor_within w hp.1 (roc_live w (count_mul w hx hx xx) ce) ps)
    ((op_shift w (an_swap w ce) (an_swap w ae)).mpr ca)

#print axioms op_double_band_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
