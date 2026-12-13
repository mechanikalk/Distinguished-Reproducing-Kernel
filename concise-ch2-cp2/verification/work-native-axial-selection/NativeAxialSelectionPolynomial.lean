import NativeAxialSelectionRead
import NativeAxialSelectionConjugate

/-! A nonzero change of scale preserves the two coefficients detected by the two axial readings. Use the ordered norm at x and at 1 + x. -/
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

variable {M N D : X → X → Prop}

theorem conjugate_polynomial (p : Spine Q e f o) (m : NormsCentral Q e f)
    (nb : ¬ Origin Q b) (l : Times Q e f b x z) (r : Times Q e f y b z) :
    SamePolynomial Q e f x y := by
  have ops := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  have rx := (product_axes l).2
  have ry := (product_axes r).1
  obtain ⟨_,ax⟩ := adjoint_exists p rx
  obtain ⟨_,ay⟩ := adjoint_exists p ry
  obtain ⟨_,xx⟩ := p.product rx ax.1
  have yy := conjugate_norm p m nb l r ax ay xx
  obtain ⟨_,sx⟩ := ops.sum_exists p.origin rx ax.1
  obtain ⟨_,sy⟩ := ops.sum_exists p.origin ry ay.1
  obtain ⟨_,ex⟩ := ops.sum_exists p.origin one rx
  obtain ⟨_,ey⟩ := ops.sum_exists p.origin one ry
  obtain ⟨_,eu⟩ := ops.sum_exists p.origin one ax.1
  obtain ⟨_,ev⟩ := ops.sum_exists p.origin one ay.1
  obtain ⟨_,t,w⟩ := conjugate_translate p l r (ops.commute p.origin ex) (ops.commute p.origin ey)
  obtain ⟨_,u⟩ := p.product ex.1 eu.1
  have v := conjugate_norm p m nb t w ((adjoint_unit p).add p ax ex eu)
    ((adjoint_unit p).add p ay ey ev) u
  obtain ⟨_,ez⟩ := ops.sum_exists p.origin one sx.1
  obtain ⟨_,ek⟩ := ops.sum_exists p.origin one sy.1
  obtain rfl := ops.cancel p.origin (ops.commute p.origin (gap_expand p ex eu u sx ez xx))
    (ops.commute p.origin (gap_expand p ey ev v sy ek yy))
  exact ⟨_,_,_,_,ax,ay,xx,yy,sx,ops.cancel p.origin ek ez ▸ sy⟩

theorem adjoint_polynomial (p : Spine Q e f o) (m : NormsCentral Q e f)
    (a : Adjoint Q e f x y) : SamePolynomial Q e f x y := by
  obtain ⟨_,xy⟩ := p.product a.radial a.1
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,s⟩ := ops.sum_exists p.origin a.radial a.1
  exact ⟨_,_,_,_,a,a.reverse p,xy,reverse_square p m a xy,s,ops.commute p.origin s⟩

#print axioms conjugate_polynomial
#print axioms adjoint_polynomial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
