import NativeTableResponseForcing

/-! The motion reading is exactly equivalent to the reference-area rule confined to the marked line. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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

theorem axial_iff : LineRule Q e K ↔ AxialArea Q e f K := by
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  constructor
  · intro r x y rx ry
    obtain ⟨k,adj⟩ := adjoint_exists p ry
    obtain ⟨_,xk⟩ := p.product rx adj.1
    obtain ⟨_,kx⟩ := p.product adj.1 rx
    obtain ⟨_,ea⟩ := m.sum_exists p.origin one (product_axis xk)
    obtain ⟨_,eb⟩ := m.sum_exists p.origin one (product_axis kx)
    obtain ⟨_,ht⟩ := p.product ea.1 eb.1
    obtain ⟨w,uh⟩ := p.product (product_axis ht) ea.1
    have val (z : X) := at_line (z:=z) p r adj xk kx ea eb ht uh
    exact ⟨⟨w,(val w).mpr rfl⟩,fun z j =>
      (line_response p rx ry adj xk kx ea eb ht uh).mpr ((val z).mp j)⟩
  · intro r U V x y k u v ux vk ry same z
    have rx := u.ray ux
    obtain ⟨_,adj⟩ := adjoint_exists p ry
    obtain rfl := (probe_equal p (line_pair p one adj (p.unit_left adj.1))
      (probe_unit p (v.ray vk))).mp same
    obtain ⟨_,xk⟩ := p.product rx adj.1
    obtain ⟨_,kx⟩ := p.product adj.1 rx
    obtain ⟨_,ea⟩ := m.sum_exists p.origin one (product_axis xk)
    obtain ⟨_,eb⟩ := m.sum_exists p.origin one (product_axis kx)
    obtain ⟨_,ht⟩ := p.product ea.1 eb.1
    obtain ⟨w,uh⟩ := p.product (product_axis ht) ea.1
    obtain ⟨⟨l,j⟩,test⟩ := r x y rx ry
    have val {t} (g : K x y t) := (line_response p rx ry adj xk kx ea eb ht uh).mp (test t g)
    exact Iff.trans ⟨val,fun eq => ((val j).trans eq.symm) ▸ j⟩
      (return_iff p u v ux vk xk kx ea eb ht uh).symm

#print axioms axial_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
