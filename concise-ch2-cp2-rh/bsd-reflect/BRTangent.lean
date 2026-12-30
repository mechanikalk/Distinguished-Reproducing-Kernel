import BZReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c x y m l z u : X}

/-- Set z = x + a and take Y = y + ma on the tangent. Contact makes
    m(y + Y) equal to x(x + z) + z², so the two squares change by the
    same amount as the cubes. This also covers a blank displacement. -/
theorem br_tangent (w : rw_marked Q e o f M D P)
    (pt : BJPoint Q e o c x y) (rm : ZRational Q e o m)
    (hit : BPContact Q e o m x y) (xx : IntrinsicSum Q x x l)
    (lz : IntrinsicSum Q l z u) (mm : am_mul Q e o m m u) :
    ∃ Z, BJPoint Q e o c z Z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨rx,ry,A,J,⟨_,sq,cube⟩,yy,Ac⟩ := pt
  obtain ⟨_,_,_,_,x2,twice,triple,my,tt⟩ := hit
  have x3 := am_move w cube am_refl (am_congr w sq x2 am_refl am_refl) am_refl
  have rz := zr_sub w (zr_mul w rm rm mm) (zr_add w rx rx xx) lz
  obtain ⟨a,xa⟩ := grp.reversible.onto x z
  have ra := zr_sub w rz rx xa
  have ax := zr_axis w rx
  have aa := zr_axis w ra
  have az := zr_axis w rz
  have am := zr_axis w rm
  obtain ⟨b,ma,_⟩ := am_total w am a
  obtain ⟨Y,yb⟩ := plus y b
  have rY := zr_add w ry (zr_mul w rm ra ma) yb
  obtain ⟨s,yY⟩ := plus y Y
  obtain ⟨v,ms,_⟩ := am_total w am s
  obtain ⟨D',av,_⟩ := am_total w aa v
  obtain ⟨H,YY,_⟩ := am_total w (zr_axis w rY) Y
  have bs := am_compose w (aq_comm w ma aa) ms av
  have gap := bp_square_gap w yy YY yY yb bs
  obtain ⟨_,mb,_⟩ := am_total w am b
  obtain ⟨_,mY,_⟩ := am_total w am Y
  have au := aq_comm w (am_compose w mm ma mb) aa
  have change := defect_assoc w tt (ag_distrib w yb my mb mY) (ag_distrib w yY my mY ms)
  obtain ⟨d,xd⟩ := plus x z
  obtain ⟨_,ax',_⟩ := am_total w aa x
  obtain ⟨_,ad,_⟩ := am_total w aa d
  obtain ⟨_,xz,_⟩ := am_total w ax z
  obtain ⟨k,xk,_⟩ := am_total w ax d
  obtain ⟨Z,z2,_⟩ := am_total w az z
  have step := bp_square_gap w x2 z2 xd xa ad
  have first := defect_assoc w twice (ag_distrib w xa x2 (aq_comm w ax' ax) xz)
    (ag_distrib w xd x2 xz xk)
  have full := bp_grid w triple (ag_distrib w (az_rotate w xx xd lz) ax' ad au)
    change first step
  obtain ⟨_,ak,_⟩ := am_total w aa k
  obtain ⟨_,aZ,_⟩ := am_total w aa Z
  obtain ⟨_,xZ,_⟩ := am_total w ax Z
  obtain ⟨N,z3,_⟩ := am_total w az Z
  have delta := az_rotate w (ag_distrib w step x3 (packet_commute w ad xk ak) xZ)
    (ag_distrib w full ak aZ av) (ad_right w grp xa xZ aZ z3)
  exact ⟨Y,rz,rY,N,H,⟨Z,z2,z3⟩,YY,bp_swap w Ac gap delta⟩

#print axioms br_tangent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
