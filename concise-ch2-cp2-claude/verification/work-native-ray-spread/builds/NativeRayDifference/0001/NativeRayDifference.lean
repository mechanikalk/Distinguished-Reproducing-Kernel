import NativeRayBase

/-! Represent x and y by differences b − a and d − c.
Their sum has endpoints a + c and b + d. For the product the
cross terms ad + bc form the lower endpoint and ac + bd the upper.
Both distributive laws apply in the displayed factor order. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)
open PencilMoves (product_axis)

variable {X : Type} {Q : X → X → Prop} {e f o a b c d x y z r s t w u v : X}

theorem ray_difference_add (p : Spine Q e f o) (ax : Plus Q e f a x b)
    (cy : Plus Q e f c y d) (ac : Plus Q e f a c u) (bd : Plus Q e f b d v)
    (xy : Plus Q e f x y z) : Plus Q e f u z v :=
  p.plus_medial ac xy ax cy bd

theorem ray_difference_mul (p : Spine Q e f o) (ax : Plus Q e f a x b)
    (cy : Plus Q e f c y d) (ad : Times Q e f a d r) (bc : Times Q e f b c s)
    (ac : Times Q e f a c t) (bd : Times Q e f b d w) (neg : Plus Q e f r s u)
    (pos : Plus Q e f t w v) (xy : Times Q e f x y z) : Plus Q e f u z v := by
  have ops := Seed.moves p.incidence p.moves
  have ry := (product_axes xy).2
  obtain ⟨_,ay⟩ := p.product (product_axes ad).1 ry
  obtain ⟨_,by'⟩ := p.product (product_axes bd).1 ry
  obtain ⟨_,ts⟩ := ops.sum_exists p.origin (product_axis ac) (product_axis bc)
  have lower := p.left_dist cy ac ay ad
  have upper := p.left_dist cy bc by' bd
  have gap := p.right_dist ax ay xy by'
  have lo := add_chain p (ops.commute p.origin lower) ts neg
  have hi := add_chain p (ops.commute p.origin upper) (ops.commute p.origin ts)
    (ops.commute p.origin pos)
  exact ops.commute p.origin (add_chain p (ops.commute p.origin gap) lo hi)

#print axioms ray_difference_add
#print axioms ray_difference_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
