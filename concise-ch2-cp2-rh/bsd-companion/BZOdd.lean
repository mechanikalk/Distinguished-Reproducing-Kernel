import BYReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f g n r : X}

/-- If g x² = n y² is live, then n g = (g x / y)². Its count
    root is divisible by n, so a second factor of n must occur in g. -/
theorem bz_odd (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hg : rc_count Q e o g)
    (odd : ¬ CountDvd Q e o n g) (nr : ¬ SameRow Q r o)
    (left : BFBy Q e o g r) (right : BFBy Q e o n r) : False := by
  obtain ⟨A,⟨x,rx,xx⟩,gA⟩ := left
  obtain ⟨B,⟨y,ry,yy⟩,nB⟩ := right
  have ny : ¬ SameRow Q y o := fun yo =>
    nr ((am_zero w nB).mpr (.inr ((am_zero w yy).mpr (.inl yo))))
  have ag := cd_axis w hg
  obtain ⟨k,hk,ng⟩ := cd_mul w prime.1 hg
  obtain ⟨_,gg,_⟩ := am_total w ag g
  obtain ⟨_,gx,_⟩ := am_total w ag x
  obtain ⟨_,gr,_⟩ := am_total w ag r
  have sq := rr_square_product w gg xx gx (am_compose w gg gA gr)
  have kB := am_compose w (aq_comm w ng ag) nB gr
  have Bk := aq_comm w kB (am_closed w yy (ad_axis w yy))
  have rat := zr_mul w (zr_whole w (.inl hg)) rx gx
  obtain ⟨a,ha,aa⟩ := bh_root w hk (bp_square_distance w ry rat ny yy Bk sq)
  have na := (bhc_square w prime ha aa).mp ⟨g,hg,ng⟩
  obtain ⟨_,_,nn⟩ := cd_mul w prime.1 prime.1
  exact odd (bhc_unscale w prime.2.1 prime.1 nn ng (bhc_lift w nn aa (bhc_signed na)))

#print axioms bz_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
