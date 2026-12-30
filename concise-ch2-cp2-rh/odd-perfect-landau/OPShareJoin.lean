import OPShareSource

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

/-- Raise the common bound from x to y and use one additional
    copy of y for the exponent of the removed block. -/
theorem op_share_join (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hy : rc_count Q e o y)
    (ax : Within Q e o x y) (by' : Within Q e o b y)
    (jt : IntrinsicSum Q j e t) (ab : IntrinsicSum Q a b k)
    (jx : am_mul Q e o j x m) (ix : IntrinsicSum Q i m n)
    (small : Within Q e o a n) :
    ∃ r s, am_mul Q e o t y r ∧ IntrinsicSum Q i r s ∧ Within Q e o k s := by
  obtain ⟨u,_,jy⟩ := cd_mul w hj hy
  obtain ⟨r,_,ty⟩ := cd_mul w (rc_succ hj jt) hy
  obtain ⟨z,iu⟩ := (an_group w).reversible.toProbeSum.total i u
  obtain ⟨s,ir⟩ := (an_group w).reversible.toProbeSum.total i r
  have nz := (op_shift w ix iu).mpr (op_within_mul w hj ax jx jy)
  have uy := ad_right w (an_group w) jt jy am_one_left ty
  exact ⟨r,s,ty,ir,op_limit_add w (within_trans w small nz) by' ab (bezout_translate w uy iu ir)⟩

#print axioms op_share_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
