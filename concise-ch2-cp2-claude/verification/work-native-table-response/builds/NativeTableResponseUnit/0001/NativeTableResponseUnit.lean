import NativeTableResponseBase

/-! A single measured pair determines the constant row and pins the unit incidence. -/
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

theorem Reference.origin_row (k : Reference Q e f K) : ConstantRow K o e := by
  intro y
  obtain ⟨z,g⟩ := k.1 o y
  have eq := k.2 o y z g e f e (tangent_origin p y e) (tangent_origin p y f) (unit_area p)
  exact eq ▸ g

theorem Reference.form_edge (k : Reference Q e f K) (h : Projective.form Q e true x y o) :
    KernelEdges K x y := by
  obtain ⟨z,g⟩ := k.1 x y
  have ro : Radial Q e o := zero_axis p.origin
  have go := p.row_zero ro
  have m := p.times_zero_right ro
  have zero : Area Q e f o o o := ⟨_,_,_,_,_,_,go,go,m,m,
    (Seed.moves p.incidence p.moves).plus_zero ro p.origin⟩
  have eq := k.2 x y z g o o o (tangent_collapse p h e) (tangent_collapse p h f) zero
  exact ⟨o,e,eq ▸ g,k.origin_row p⟩

theorem Reference.anchor (k : Reference Q e f K) (edge : ∀ x, KernelEdges K x e → Q x e) :
    Anchor Q e := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨x,sum⟩ := m.solve p.origin (a:=e) (.inl rfl) (zero_axis p.origin)
  have neg := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin sum)
  exact ⟨o,x,p.origin,neg.1,neg.2.2.2,edge x (k.form_edge p (p.unit_form sum))⟩

#print axioms Reference.origin_row
#print axioms Reference.form_edge
#print axioms Reference.anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
