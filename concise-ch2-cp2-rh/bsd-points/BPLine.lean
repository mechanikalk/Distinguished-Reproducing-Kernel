import BSDVertical

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m r x d y u v j k h b c t z : X}

/-- Compare the square of the ordinate y = mr + d with the product rt.
    Removing the common terms r(m²r + 2md) leaves rc = d². Only sums
    are cancelled, so the same test includes the vertical at r = 0. -/
theorem bp_line (w : rw_marked Q e o f M D P)
    (mr : am_mul Q e o m r x) (xd : IntrinsicSum Q x d y) (rd : Aligned Q e d)
    (mm : am_mul Q e o m m u) (md : am_mul Q e o m d v) (vv : IntrinsicSum Q v v j)
    (dd : am_mul Q e o d d k) (ur : am_mul Q e o u r h) (hj : IntrinsicSum Q h j b)
    (bt : IntrinsicSum Q b c t) (rt : am_mul Q e o r t z) (rr : Aligned Q e r) :
    am_mul Q e o y y z ↔ am_mul Q e o r c k := by
  have grp := an_group w
  have rx := am_closed w mr rr
  have rm := aq_comm w mr rr
  obtain ⟨_,mx,_⟩ := am_total w (ad_axis w mr) x
  have mh := am_move w mx am_refl am_refl (am_rev (am_assoc w mm mr ur mx))
  obtain ⟨_,rh,_⟩ := am_total w rr h
  obtain ⟨_,rv,_⟩ := am_total w rr v
  obtain ⟨_,rj,_⟩ := am_total w rr j
  obtain ⟨_,rb,_⟩ := am_total w rr b
  have xx := am_compose w rm mh rh
  have cross := am_compose w rm md rv
  obtain ⟨_,xy,_⟩ := am_total w rx y
  obtain ⟨_,dy,_⟩ := am_total w rd y
  have first := defect_assoc w (ag_distrib w xd xx cross xy)
    (ag_distrib w vv rv rv rj) (ag_distrib w hj rh rj rb)
  have last := ag_distrib w xd (aq_comm w cross rd) dd dy
  constructor
  · intro yy
    obtain ⟨_,rc,_⟩ := am_total w rr c
    have sum := defect_assoc w first last (ad_right w grp xd xy dy yy)
    exact am_move w rc am_refl am_refl (grp.cancel (ag_distrib w bt rb rc rt) sum am_refl)
  intro rc
  obtain ⟨_,yy,_⟩ := am_total w (an_sum_axis w rx rd xd) y
  have sum := az_rotate w first last (ag_distrib w bt rb rc rt)
  exact am_move w yy am_refl am_refl (grp.single (ad_right w grp xd xy dy yy) sum)

#print axioms bp_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
