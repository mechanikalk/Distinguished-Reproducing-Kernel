import HJUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {A B C E G H I J N U V W Y Z : X}


/-- Eliminating the lower reading from consecutive steps gives the
    earlier continuant. The other coordinate obeys the same equation. -/
theorem hj_lower (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n q) (qt : IntrinsicSum Q q z t)
    (one : NormStep Q e o z n u h v j) (two : NormStep Q e o z n v j y k)
    (nh : am_mul Q e o n h a) (tj : am_mul Q e o t j b) :
    IntrinsicSum Q k a b := by
  obtain ⟨c,d,zu,hc,nu,dj⟩ := one
  obtain ⟨r,_,zv,jr,_,_⟩ := two
  have rn := ad_axis w nu
  have rz := ad_axis w zu
  obtain ⟨_,zd,_⟩ := am_total w rz d
  obtain ⟨_,zj,_⟩ := am_total w rz j
  obtain ⟨_,nj,_⟩ := am_total w rn j
  obtain ⟨_,qj,_⟩ := am_total w (an_sum_axis w am_unit rn en) j
  have sum := ag_distrib w hc nh (packet_commute w zu nu zd) nj
  have split := ag_distrib w dj zd zj zv
  have mid := ad_right w (an_group w) en am_one_left nj qj
  have total := ad_right w (an_group w) qt qj zj tj
  obtain ⟨_,ar⟩ := (an_group w).reversible.toProbeSum.total a r
  exact defect_assoc w jr (an_swap w ar) (az_rotate w mid (defect_assoc w sum split ar) total)

/-- Combine only the first entry of the first column and the second
    entry of the second column, retaining the same step on both. -/
theorem hj_diagonals (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n q) (qt : IntrinsicSum Q q z t)
    (left : NormStep Q e o z n u h v j) (right : NormStep Q e o z n U H V J)
    (next : NormStep Q e o z n v j y k) (last : NormStep Q e o z n V J Y N)
    (first : IntrinsicSum Q u H a) (middle : IntrinsicSum Q v J b)
    (final : IntrinsicSum Q y N c) (na : am_mul Q e o n a r)
    (tb : am_mul Q e o t b s) : IntrinsicSum Q c r s := by
  obtain ⟨_,nz⟩ := (an_group w).reversible.toProbeSum.total n z
  obtain ⟨_,nu,_⟩ := am_total w (ad_axis w na) u
  obtain ⟨_,nH,_⟩ := am_total w (ad_axis w na) H
  obtain ⟨_,tv,_⟩ := am_total w (ad_axis w tb) v
  obtain ⟨_,tJ,_⟩ := am_total w (ad_axis w tb) J
  have one := continuant w nz (an_swap w (az_rotate w en nz qt)) left next nu tv
  have two := hj_lower w en qt right last nH tJ
  exact raq_medial w one two final (ag_distrib w first nu nH na) (ag_distrib w middle tv tJ tb)

#print axioms hj_lower
#print axioms hj_diagonals
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
