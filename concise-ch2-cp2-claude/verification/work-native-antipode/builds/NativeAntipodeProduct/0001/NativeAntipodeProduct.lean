import NativeAntipodeCentral
import NativeAntipodeRepresent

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

/- In (xy)(y*x*) only the middle norm must pass a scalar. -/
theorem square_combine (p : Spine Q e f o) (m : NormsCentral Q e f)
    (ly : Adjoint Q e f y v) (l : Times Q e f x u a) (r : Times Q e f y v b)
    (xy : Times Q e f x y c) (vu : Times Q e f v u d) (t : Times Q e f a b z) :
    Times Q e f c d z := by
  obtain ⟨_,bu⟩ := p.product (product_axis r) (product_axes l).2
  have ub := m ly r (product_axes l).2 bu
  have xu := commute_reassociate p l ub t
  have yd := commute_reassociate p r vu bu
  exact p.associate xy yd xu

theorem square_product (p : Spine Q e f o) (m : NormsCentral Q e f)
    (l : SquareValue Q e f a) (r : SquareValue Q e f b) (t : Times Q e f a b z) :
    SquareValue Q e f z := by
  obtain ⟨x,u,hx,xu⟩ := l
  obtain ⟨y,v,hy,yv⟩ := r
  obtain ⟨_,xy⟩ := p.product hx.radial hy.radial
  obtain ⟨_,vu⟩ := p.product hy.1 hx.1
  exact ⟨_,_,hx.product p hy xy vu,square_combine p m hy xu yv xy vu t⟩

theorem square_inverse (p : Spine Q e f o) (m : NormsCentral Q e f)
    (l : SquareValue Q e f a) (t : Times Q e f a b e) : SquareValue Q e f b := by
  obtain ⟨x,u,hx,xu⟩ := l
  obtain ⟨y,uy⟩ := p.product hx.1 (product_axes t).2
  have xy := commute_reassociate p xu uy t
  obtain ⟨v,hy⟩ := adjoint_exists p (product_axis uy)
  obtain ⟨_,yv⟩ := p.product hy.radial hy.1
  obtain ⟨_,prod⟩ := p.product (product_axis xu) (product_axis yv)
  have one := square_combine p m hy xu yv xy (hx.inverse p hy xy) prod
  have eq := p.incidence.rays.single one (p.unit_left (.inl rfl))
  have na : ¬ Origin Q a := by
    intro ha
    obtain rfl := p.pin ha
    exact p.unit ((p.incidence.rays.single t (p.times_zero_left (product_axes t).2)).symm ▸ p.origin)
  exact ⟨y,v,hy,cancel_factor p.incidence.rays na (eq ▸ prod) t ▸ yv⟩

#print axioms square_combine
#print axioms square_product
#print axioms square_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
