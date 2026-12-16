import NativeAntipodeDifference
import NativeAntipodeProduct
import NativeAntipodePerp

set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {d : X}
variable (p : Spine Q e f o)
include p

theorem gap_displace (x y : X) : ∃ w, IntrinsicSum Q y w x := by
  obtain ⟨_,r⟩ := (p.incidence.point_sum p.moves).onto y x
  exact ⟨_,(p.incidence.intrinsic_sum p.moves _ _ _).mp r⟩

/- The gap between the diagonal and cross sums is the diagonal
of the displacement from y to x. -/
theorem gap_distance (anc : Anchor Q e)
    (xx : Projective.pairing Q e x x a) (yy : Projective.pairing Q e y y b)
    (xy : Projective.pairing Q e x y c) (yx : Projective.pairing Q e y x d)
    (diag : Plus Q e f a b u) (cross : Plus Q e f c d v) :
    ∃ z, SquareValue Q e f z ∧ Plus Q e f v z u := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨w,s⟩ := gap_displace p x y
  obtain ⟨_,_,ww,_⟩ := pair_value p w w
  obtain ⟨_,_,wy,_⟩ := pair_value p w y
  obtain ⟨_,t⟩ := ops.sum_exists p.origin wy.1 ww.1
  have wx := add_second p s wy ww t
  obtain ⟨_,r⟩ := ops.sum_exists p.origin yy.1 wy.1
  obtain rfl := pair_unique p (add_first p s yy wy r) xy
  obtain ⟨_,k⟩ := ops.sum_exists p.origin yx.1 wx.1
  obtain rfl := pair_unique p (add_first p s yx wx k) xx
  obtain ⟨_,l⟩ := ops.sum_exists p.origin xy.1 ww.1
  have f := add_chain p r t l
  have yd := ops.plus_zero yx.1 p.origin
  have g := p.plus_medial (ops.commute p.origin f) yd (ops.commute p.origin k)
    (ops.plus_zero yy.1 p.origin) diag
  exact ⟨_,diagonal_square p anc ww,
    p.plus_medial cross (ops.plus_zero ww.1 p.origin) l yd g⟩

/- When t H(y,y) = H(x,y), the residual w in x = t y + w
is perpendicular to y. Its diagonal is H(x,x) minus t H(y,x). -/
theorem gap_project (anc : Anchor Q e)
    (xx : Projective.pairing Q e x x a) (yy : Projective.pairing Q e y y b)
    (xy : Projective.pairing Q e x y c) (yx : Projective.pairing Q e y x d)
    (tb : Times Q e f t b c) (td : Times Q e f t d r) :
    ∃ z, SquareValue Q e f z ∧ Plus Q e f r z a := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨g,sc⟩ := scale_full p (product_axes tb).1 y
  obtain ⟨w,s⟩ := gap_displace p x g
  obtain ⟨_,_,ww,_⟩ := pair_value p w w
  obtain ⟨_,_,wy,_⟩ := pair_value p w y
  obtain ⟨_,k⟩ := ops.sum_exists p.origin xy.1 wy.1
  obtain rfl := pair_unique p (add_first p s (scale_pairing_left p sc yy tb) wy k) xy
  obtain rfl := ops.cancel p.origin k (ops.plus_zero xy.1 p.origin)
  have gw := scale_pairing_left p sc (square_zero_flip p wy) (p.times_zero_right sc.1)
  have wx := add_second p s (square_zero_flip p gw) ww
    (ops.commute p.origin (ops.plus_zero ww.1 p.origin))
  obtain ⟨_,l⟩ := ops.sum_exists p.origin (product_axis td) ww.1
  have eq := pair_unique p (add_first p s (scale_pairing_left p sc yx td) wx l) xx
  exact ⟨_,diagonal_square p anc ww,eq ▸ l⟩

#print axioms gap_displace
#print axioms gap_distance
#print axioms gap_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
