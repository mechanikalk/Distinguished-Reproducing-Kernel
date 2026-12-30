import BCReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Subtract the evaluation at the trial distance v from the two
    remaining distances, retaining their product. -/
theorem bs_cross (w : rw_marked Q e o f M D P)
    (rv : Aligned Q e v)
    (vY : IntrinsicSum Q v y s) (vZ : IntrinsicSum Q v z t)
    (tY : IntrinsicSum Q t y l) (st : am_mul Q e o s t A)
    (vl : am_mul Q e o v l b) (yz : am_mul Q e o y z c) :
    IntrinsicSum Q b c A := by
  obtain ⟨_,vt,_⟩ := am_total w rv t
  obtain ⟨_,vy,_⟩ := am_total w rv y
  obtain ⟨_,yt,_⟩ := am_total w (ad_axis w yz) t
  have left := ag_distrib w tY vt vy vl
  have right := ag_distrib w vZ (aq_comm w vy (ad_axis w yz)) yz yt
  exact defect_assoc w left right (ad_right w (an_group w) vY vt yt st)

/-- Preserve the value in the residual calculation before making
    the zero test. This includes coincident distances. -/
theorem bs_residual (w : rw_marked Q e o f M D P)
    (rv : Aligned Q e v)
    (vX : IntrinsicSum Q v x r) (vY : IntrinsicSum Q v y s)
    (vZ : IntrinsicSum Q v z t) (tY : IntrinsicSum Q t y l)
    (st : am_mul Q e o s t A) (hit : am_mul Q e o r A k)
    (xl : am_mul Q e o x l g) (gap : IntrinsicSum Q A g B)
    (vB : am_mul Q e o v B d) (yz : am_mul Q e o y z c)
    (xc : am_mul Q e o x c m) : IntrinsicSum Q d m k := by
  have rx := ad_axis w xl
  obtain ⟨b,vl,_⟩ := am_total w rv l
  have edge := bs_cross w rv vY vZ tY st vl yz
  obtain ⟨_,vA,_⟩ := am_total w rv A
  obtain ⟨_,xA,_⟩ := am_total w rx A
  obtain ⟨_,vg,_⟩ := am_total w rv g
  have first := ag_distrib w gap vA vg vB
  have xb := packet_commute w vl xl vg
  have last := ag_distrib w edge xb xc xA
  exact defect_assoc w first last (ad_right w (an_group w) vX vA xA hit)

/-- At the opposite split abscissa the trace is blank. The line's
    square is the exact shortfall in the cut equation. -/
theorem bs_line (w : rw_marked Q e o f M D P)
    (rr : Aligned Q e r) (rd : Aligned Q e d)
    (mr : am_mul Q e o m r x) (xd : IntrinsicSum Q x d y)
    (mm : am_mul Q e o m m u) (md : am_mul Q e o m d v) (vv : IntrinsicSum Q v v j)
    (dd : am_mul Q e o d d k) (ur : am_mul Q e o u r h) (hj : IntrinsicSum Q h j b)
    (bc : IntrinsicSum Q b c o) (rc : am_mul Q e o r c l)
    (yy : am_mul Q e o y y t) : IntrinsicSum Q l t k := by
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
  have sum := defect_assoc w first last (ad_right w grp xd xy dy yy)
  have cancel := ag_distrib w bc rb rc (am_zero_right w rr)
  exact az_rotate w (an_swap w cancel) sum (grp.reversible.toProbeSum.zero (ra_origin w) k).1

#print axioms bs_cross
#print axioms bs_residual
#print axioms bs_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
