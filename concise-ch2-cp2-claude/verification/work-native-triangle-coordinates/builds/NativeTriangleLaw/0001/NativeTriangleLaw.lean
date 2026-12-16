import NativeTriangleLawMultiply

/-! For given Cartesian inputs the coefficient formulas produce output points and characterize both arithmetic graphs. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


theorem Cartesian.product_central (p : Spine Q e f o) (phase : AxialPhase Q e f o i)
    (cx : Cartesian Q e f i x a b) (cy : Cartesian Q e f i y r s)
    (ca : ScalarCentre Q e f a) (cb : ScalarCentre Q e f b) :
    ∃ z u v, Times Q e f x y z ∧ CartesianProduct Q e f a b r s u v ∧
      Cartesian Q e f i z u v := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,xy⟩ := p.product cx.radial cy.radial
  obtain ⟨_,ar⟩ := p.product cx.realPart.1 cy.realPart.1
  obtain ⟨_,bs⟩ := p.product cx.imagPart.1 cy.imagPart.1
  obtain ⟨_,as'⟩ := p.product cx.realPart.1 cy.imagPart.1
  obtain ⟨_,br⟩ := p.product cx.imagPart.1 cy.realPart.1
  obtain ⟨u,real⟩ := ops.solve p.origin (product_axis bs) (product_axis ar)
  obtain ⟨v,imag⟩ := ops.sum_exists p.origin (product_axis as') (product_axis br)
  have coef : CartesianProduct Q e f a b r s u v := ⟨_,_,_,_,ar,bs,as',br,real,imag⟩
  exact ⟨_,u,v,xy,coef,cx.mul_central p phase cy ca cb xy coef⟩

theorem Cartesian.product_norms (p : Spine Q e f o) (m : NormsCentral Q e f)
    (phase : AxialPhase Q e f o i) (cx : Cartesian Q e f i x a b)
    (cy : Cartesian Q e f i y r s) :
    ∃ z u v, Times Q e f x y z ∧ CartesianProduct Q e f a b r s u v ∧
      Cartesian Q e f i z u v :=
  cx.product_central p phase cy (fixed_centre p m cx.realPart) (fixed_centre p m cx.imagPart)

theorem Cartesian.product (p : Spine Q e f o) (c : Abelian Q e f)
    (phase : AxialPhase Q e f o i) (cx : Cartesian Q e f i x a b)
    (cy : Cartesian Q e f i y r s) :
    ∃ z u v, Times Q e f x y z ∧ CartesianProduct Q e f a b r s u v ∧
      Cartesian Q e f i z u v :=
  cx.product_central p phase cy (fun h => c h) (fun h => c h)

theorem Cartesian.plus_iff (p : Spine Q e f o) (cx : Cartesian Q e f i x a b)
    (cy : Cartesian Q e f i y r s) :
    Plus Q e f x y z ↔ ∃ u v, CartesianSum Q e f a b r s u v ∧ Cartesian Q e f i z u v := by
  obtain ⟨_,_,_,xy,coef,d⟩ := cx.sum p cy
  constructor
  · intro t
    exact ⟨_,_,coef,p.incidence.single p.moves xy t ▸ d⟩
  rintro ⟨_,_,pair,k⟩
  obtain ⟨rfl,rfl⟩ := coef.single p pair
  exact d.single p k ▸ xy

theorem Cartesian.times_iff (p : Spine Q e f o) (c : Abelian Q e f)
    (phase : AxialPhase Q e f o i) (cx : Cartesian Q e f i x a b)
    (cy : Cartesian Q e f i y r s) :
    Times Q e f x y z ↔ ∃ u v, CartesianProduct Q e f a b r s u v ∧ Cartesian Q e f i z u v := by
  obtain ⟨_,_,_,xy,coef,d⟩ := cx.product p c phase cy
  constructor
  · intro t
    exact ⟨_,_,coef,p.incidence.rays.single xy t ▸ d⟩
  rintro ⟨_,_,pair,k⟩
  obtain ⟨rfl,rfl⟩ := coef.single p pair
  exact d.single p k ▸ xy

#print axioms Cartesian.product_central
#print axioms Cartesian.product_norms
#print axioms Cartesian.product
#print axioms Cartesian.plus_iff
#print axioms Cartesian.times_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
