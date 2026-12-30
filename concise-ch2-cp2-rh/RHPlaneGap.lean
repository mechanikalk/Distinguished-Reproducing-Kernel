import RHAxisGap
import RHSignedMinor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p q n m a b x d u v : X}

/-- On the entire plane the two mixed pairings plus the diagonal of the
    difference give the sum of the two original diagonals. -/
theorem plane_gap (w : rw_marked Q e o f M D P)
    (pn : ap_value Q e o p p n) (qm : ap_value Q e o q q m)
    (qx : IntrinsicSum Q q x p) (xd : ap_value Q e o x x d)
    (pq : ap_value Q e o p q a) (qp : ap_value Q e o q p b)
    (sum : IntrinsicSum Q n m u) (cross : IntrinsicSum Q a b v) :
    IntrinsicSum Q v d u := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,xq,_⟩ := ap_total w x q
  obtain ⟨_,ml'⟩ := total m l
  have ml := (ag_rows w am_refl am_refl (ap_unique w (ap_add w qm xq qx ml') pq)).mp ml'
  obtain ⟨k,ld⟩ := total l d
  have xp := ah_add_right w xq xd qx ld
  obtain ⟨_,bk'⟩ := total b k
  have bk := (ag_rows w am_refl am_refl (ap_unique w (ap_add w qp xp qx bk') pn)).mp bk'
  obtain ⟨_,bl⟩ := total b l
  have im := defect_assoc w bl (an_swap w ml) (an_swap w cross)
  have id' := defect_assoc w bl ld bk
  exact defect_assoc w (an_swap w im) id' (an_swap w sum)

/-- The diagonal of a difference vanishes exactly for equal plane rows. -/
theorem plane_distance (w : rw_marked Q e o f M D P) (p q : X) :
    ∃ x d, IntrinsicSum Q q x p ∧ ap_value Q e o x x d ∧
      (SameRow Q d o ↔ SameRow Q p q) := by
  have group := an_group w
  obtain ⟨x,qx⟩ := group.reversible.onto q p
  obtain ⟨d,xd,_⟩ := ap_total w x x
  have xp : SameRow Q x o ↔ SameRow Q p q :=
    ⟨fun h => am_rev ((rc_add_zero w h).mp qx),
      fun h => group.cancel qx (group.reversible.toProbeSum.zero (ra_origin w) q).2 h⟩
  exact ⟨x,d,qx,xd,(ah_anisotropic w xd).trans xp⟩

#print axioms plane_gap
#print axioms plane_distance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
