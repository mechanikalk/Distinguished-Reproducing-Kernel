import NativePolarTransportEvaluateForm
import NativePolarTransportConjugate

/-! Compare the same pair of grid points in opposite orders. The two evaluations force additivity of the projected adjoint. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem Adjoint.add (hx : Adjoint Q e f x u) (hy : Adjoint Q e f y v)
    (xy : Plus Q e f x y z) (uv : Plus Q e f u v w) : Adjoint Q e f z w := by
  apply (adjoint_iff p xy.1 uv.1).mpr
  intro t k tk
  have rt := (product_axes tk).1
  obtain ⟨_,ht⟩ := adjoint_exists p rt
  obtain ⟨_,g⟩ := p.incidence.make p.moves hx.1 hy.1
  obtain ⟨_,j⟩ := p.incidence.make p.moves rt rt
  obtain ⟨_,tx⟩ := p.product rt hx.radial
  obtain ⟨_,ty⟩ := p.product rt hy.radial
  obtain ⟨_,us⟩ := p.product hx.1 ht.1
  obtain ⟨_,vs⟩ := p.product hy.1 ht.1
  obtain ⟨_,ws⟩ := p.product uv.1 ht.1
  have l := evaluate_form p g j ht ht us vs (p.right_dist uv us vs ws)
  have r := evaluate_form p j g (hx.reverse p) (hy.reverse p) tx ty (p.left_dist xy tx ty tk)
  have symm {a b : X} : Q a b ↔ Q b a := ⟨p.symmetric,p.symmetric⟩
  exact symm.trans (((ht.reverse p).at_unit p ws).trans (l.symm.trans (symm.trans r)))

theorem Adjoint.negative (h : Adjoint Q e f x u) (k : Adjoint Q e f y v)
    (neg : Opposite Q e f x y) : Opposite Q e f u v := by
  obtain ⟨_,g,s⟩ := neg
  obtain ⟨_,t⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin h.1 k.1
  have z := adjoint_unique p (h.add p k (p.pin g ▸ s) t) (adjoint_zero p)
  exact ⟨_,p.origin,z ▸ t⟩

theorem Adjoint.inverse (h : Adjoint Q e f x u) (k : Adjoint Q e f y v)
    (inv : Inverse Q e f x y) : Inverse Q e f v u := by
  obtain ⟨_,m⟩ := p.product k.1 h.1
  exact adjoint_unique p (h.product p k inv m) (adjoint_unit p) ▸ m

theorem adjoint_value (rx : Radial Q e x) : AxisValue Q e (Adjoint Q e f x) := by
  obtain ⟨_,h⟩ := adjoint_exists p rx
  exact ⟨_,h.1,h,fun _ w => adjoint_unique p w h⟩

#print axioms Adjoint.add
#print axioms Adjoint.negative
#print axioms Adjoint.inverse
#print axioms adjoint_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
