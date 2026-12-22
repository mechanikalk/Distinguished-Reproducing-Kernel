import OPDeleteLimit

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

/-- A first mark in a scan of even inputs is encountered
    by the endpoint, regardless of the prime's own size. -/
theorem op_cover_endpoint (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ha : rc_count Q e o a) (da : CountDvd Q e o d a)
    (hm : rc_count Q e o m) (long : OPBatch Q e o a o m u) (am : am_mul Q e o a m x)
    (hp : CountPrime Q e o p) (pu : CountDvd Q e o p u)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y) (yp : Smaller Q e o y p)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n) (pn : CountDvd Q e o p n) :
    Within Q e o y x := by
  obtain ⟨k,l,i,b,r,band,ak,ol,ii,be,pr⟩ := op_batch_hit w ha (rc_null am_refl) long hp pu
  have ai := am_move w ak am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w ol))
  have hi := count_mul w ha band.1 ai
  have di := cd_trans w da (show CountDvd Q e o a i from ⟨k,band.1,ai⟩)
  have ix := op_within_mul w ha band.2.2 ai am
  apply (op_bound w hy (count_mul w ha hm am)).resolve_right
  intro xy
  have iy := (op_bound w hy hi).resolve_left (fun yi => read_no_back w xy (within_trans w yi ix))
  exact read_no_back w yp ((op_earlier w two hy dy yy ce hp pn).mpr ⟨i,b,r,hi,di,iy,ii,be,pr⟩)

#print axioms op_cover_endpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
