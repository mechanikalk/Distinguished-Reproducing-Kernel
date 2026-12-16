import NativeTriangleBase

/-! The two coefficient relations have unique outputs. In the product, the real component u is specified by bs + u = ar. Addition uses only a spine. -/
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


def CartesianSum (Q : X → X → Prop) (e f a b r s u v : X) :=
  Plus Q e f a r u ∧ Plus Q e f b s v

def CartesianProduct (Q : X → X → Prop) (e f a b r s u v : X) :=
  ∃ l m n k, Times Q e f a r l ∧ Times Q e f b s m ∧
    Times Q e f a s n ∧ Times Q e f b r k ∧ Plus Q e f m u l ∧ Plus Q e f n k v

theorem CartesianSum.single (p : Spine Q e f o) (l : CartesianSum Q e f a b r s u v)
    (h : CartesianSum Q e f a b r s x y) : u=x ∧ v=y :=
  ⟨p.incidence.single p.moves l.1 h.1,p.incidence.single p.moves l.2 h.2⟩

theorem CartesianProduct.single (p : Spine Q e f o) (l : CartesianProduct Q e f a b r s u v)
    (h : CartesianProduct Q e f a b r s x y) : u=x ∧ v=y := by
  obtain ⟨_,_,_,_,ar,bs,as',br,real,imag⟩ := l
  obtain ⟨_,_,_,_,ar',bs',as'',br',real',imag'⟩ := h
  obtain rfl := p.incidence.rays.single ar ar'
  obtain rfl := p.incidence.rays.single bs bs'
  obtain rfl := p.incidence.rays.single as' as''
  obtain rfl := p.incidence.rays.single br br'
  exact ⟨(Seed.moves p.incidence p.moves).cancel p.origin real real',
    p.incidence.single p.moves imag imag'⟩

theorem Cartesian.add (p : Spine Q e f o) (cx : Cartesian Q e f i x a b)
    (cy : Cartesian Q e f i y r s) (xy : Plus Q e f x y z)
    (coef : CartesianSum Q e f a b r s u v) : Cartesian Q e f i z u v := by
  obtain ⟨ar,bs⟩ := coef
  obtain ⟨_,ib,hx⟩ := cx.value
  obtain ⟨_,is',hy⟩ := cy.value
  obtain ⟨_,iv⟩ := p.product (product_axes ib).1 bs.1
  exact ⟨cx.realPart.add p cy.realPart ar ar,cx.imagPart.add p cy.imagPart bs bs,
    _,iv,p.plus_medial ar (p.left_dist bs ib is' iv) hx hy xy⟩

theorem Cartesian.sum (p : Spine Q e f o) (cx : Cartesian Q e f i x a b)
    (cy : Cartesian Q e f i y r s) :
    ∃ z u v, Plus Q e f x y z ∧ CartesianSum Q e f a b r s u v ∧ Cartesian Q e f i z u v := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,xy⟩ := ops.sum_exists p.origin cx.radial cy.radial
  obtain ⟨_,ar⟩ := ops.sum_exists p.origin cx.realPart.1 cy.realPart.1
  obtain ⟨_,bs⟩ := ops.sum_exists p.origin cx.imagPart.1 cy.imagPart.1
  exact ⟨_,_,_,xy,⟨ar,bs⟩,cx.add p cy xy ⟨ar,bs⟩⟩

#print axioms CartesianSum
#print axioms CartesianProduct
#print axioms CartesianSum.single
#print axioms CartesianProduct.single
#print axioms Cartesian.add
#print axioms Cartesian.sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
