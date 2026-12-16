import NativeAxialSelectionOrbit
import NativeAxialSelectionTrace
import NativeAxialSelectionPolynomial

/-! If one axial point is central, equality of its two coefficients singles out precisely that point and its adjoint. Conversely a two-point bound on one fibre forces its representative to be central. -/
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

theorem central_roots (p : Spine Q e f o) (c : ScalarCentre Q e f x)
    (w : SamePolynomial Q e f x y) : x=y ∨ Adjoint Q e f x y := by
  obtain ⟨u,v,a,b,hx,hy,xu,yv,s,t⟩ := w
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨d,yd⟩ := ops.solve p.origin hy.radial hx.radial
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr yd).2.1
  rcases p.split rd with hz|nz
  · exact .inl (ops.single p.origin yd (ops.plus_zero hy.radial hz))
  obtain ⟨_,du⟩ := ops.sum_exists p.origin rd hx.1
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin hy.radial du.1
  obtain rfl := p.plus_assoc yd du s sum
  obtain rfl := ops.cancel p.origin sum t
  obtain ⟨_,xv⟩ := p.product hx.radial du.1
  obtain ⟨_,xd⟩ := p.product hx.radial rd
  obtain ⟨_,dv⟩ := p.product rd du.1
  have eq := ops.cancel p.origin (ops.commute p.origin (p.left_dist du xd xu xv))
    (p.right_dist yd yv dv xv)
  have xv' := cancel_factor p.incidence.rays nz (c xd) (eq.symm ▸ dv)
  exact .inr (xv'.symm ▸ hy.reverse p)

theorem short_orbit_centre (p : Spine Q e f o) (m : NormsCentral Q e f)
    (ry : Radial Q e y) (short : ∀ u, SamePolynomial Q e f x u → u=x ∨ u=y) :
    ScalarCentre Q e f x := by
  intro b z xb
  obtain ⟨rx,rb⟩ := product_axes xb
  obtain ⟨_,bx⟩ := p.product rb rx
  have c : Times Q e f x b _ := orbit_collapse p ry (by
    intro t s nt tx
    obtain ⟨u,_,ut,_⟩ := p.divide_right (product_axes tx).1 nt (product_axis tx)
    rcases short u (conjugate_polynomial p m nt tx ut) with h|h
    · exact .inl (h ▸ ut)
    exact .inr (h ▸ ut)) bx
  exact p.incidence.rays.single c xb ▸ bx

#print axioms central_roots
#print axioms short_orbit_centre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
