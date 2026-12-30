import BRReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c h v x y : X}

/-- If the constant is the sum of a count cube and a count square,
    the opposite of the cube's base supplies the abscissa. -/
theorem bn_negs (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hy : rc_count Q e o y)
    (aa : am_mul Q e o a a h) (ah : am_mul Q e o a h b)
    (yy : am_mul Q e o y y v) (bv : IntrinsicSum Q b v c)
    (ax : IntrinsicSum Q a x o) : BJPoint Q e o c x y := by
  have grp := an_group w
  obtain ⟨d,xh,_⟩ := am_total w (az_diff_axis w (cd_axis w ha) (am_null w) ax) h
  have db := ad_right w grp (an_swap w ax) xh ah am_zero_left
  have dc := az_rotate w db bv (grp.reversible.toProbeSum.zero (ra_origin w) v).1
  exact ⟨zr_whole w (.inr ⟨a,ha,ax⟩),zr_whole w (.inl hy),
    d,v,⟨h,bs_neg_sq w aa ax,xh⟩,yy,dc⟩

#print axioms bn_negs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
