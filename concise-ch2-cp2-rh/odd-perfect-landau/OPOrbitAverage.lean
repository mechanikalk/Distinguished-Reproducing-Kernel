import OPOrbitDigit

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

/-- Pass the modular average from the powers to their reduced rows. -/
theorem op_orbit_average (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hz : CountPrime Q e o z)
    (rb : IntrinsicSum Q r b c) (cd' : CongruentCount Q e o z c d)
    (hr : rc_count Q e o r) (rg : rpow_at Q e o r g b)
    (ie : IntrinsicSum Q i e j) (ig : IntrinsicSum Q i g k)
    (ht : rc_count Q e o t)
    (ix : OPOrbitRow Q e o r z t i x) (jy : OPOrbitRow Q e o r z t j y)
    (ku : OPOrbitRow Q e o r z t k u) (xx : IntrinsicSum Q x x l)
    (yu : IntrinsicSum Q y u m) : CongruentCount Q e o z l m := by
  obtain ⟨_,_,a,v,ri,ta,xv⟩ := ix
  obtain ⟨_,_,s,p,rj,ts,yp⟩ := jy
  obtain ⟨_,_,n,q,rk,tn,uq⟩ := ku
  obtain ⟨h,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  obtain ⟨f',pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have step := op_orbit_scale w two hz rb cd' hr rg ri ie ig rj rk ht ta ts tn vv pq
  exact residue_trans w hz.1 (residue_add w hz.1 hz.2.1 xv xv xx vv)
    (residue_trans w hz.1 step (residue_symm (residue_add w hz.1 hz.2.1 yp uq yu pq)))

#print axioms op_orbit_average
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
