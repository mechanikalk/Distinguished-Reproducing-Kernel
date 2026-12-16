import NativeRaySide

/-! Geometric constructions on quadrances. The input tests use only incidence, pairing, translation, and common scaling. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

def PerpendicularSum (Q : X → X → Prop) (e a b q : X) :=
  ∃ o x y z, Origin Q o ∧ Projective.pairing Q e x x a ∧ Projective.pairing Q e y y b ∧
    Projective.pairing Q e x y o ∧ IntrinsicSum Q x y z ∧ Projective.pairing Q e z z q

def ScaledProduct (Q : X → X → Prop) (e a b q : X) :=
  ∃ k u y z, ProjectiveScale Q e k e u ∧ ProjectiveScale Q e k y z ∧
    Projective.pairing Q e u u a ∧ Projective.pairing Q e y y b ∧ Projective.pairing Q e z z q

variable (p : Spine Q e f o)
include p

theorem perpendicular_sum (anc : Anchor Q e) (a b q : X) :
    PerpendicularSum Q e a b q ↔ SquareValue Q e f a ∧ SquareValue Q e f b ∧ Plus Q e f a b q := by
  constructor
  · rintro ⟨_,_,_,_,ho,xx,yy,xy,s,zz⟩
    obtain rfl := p.pin ho
    obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin xx.1 yy.1
    exact ⟨diagonal_square p anc xx,diagonal_square p anc yy,
      pair_unique p (projection_pythagoras p s xx yy xy sum) zz ▸ sum⟩
  rintro ⟨sa,sb,sum⟩
  obtain ⟨x,xx,_⟩ := perpendicular_square p anc e sa
  obtain ⟨y,yy,xy⟩ := perpendicular_square p anc x sb
  obtain ⟨_,s⟩ := sum_full p x y
  exact ⟨_,_,_,_,p.origin,xx,yy,xy,s,projection_pythagoras p s xx yy xy sum⟩

theorem ray_scaled (c : Abelian Q e f) (sc : ProjectiveScale Q e k e u)
    (sy : ProjectiveScale Q e k y z) (uu : Projective.pairing Q e u u a)
    (yy : Projective.pairing Q e y y b) (prod : Times Q e f a b q) :
    Projective.pairing Q e z z q := by
  obtain ⟨_,ad⟩ := adjoint_exists p sc.1
  obtain ⟨_,nn⟩ := p.product sc.1 ad.1
  obtain rfl := pair_unique p (square_scale p (p.unit_pair (.inl rfl)) sc ad nn) uu
  obtain ⟨_,ax⟩ := p.product sc.1 yy.1
  obtain ⟨_,xa⟩ := p.product yy.1 ad.1
  obtain ⟨_,_,rev,_⟩ := pair_value p y z
  have zy := scale_pairing_left p sy yy ax
  obtain rfl := adjoint_unique p (pair_hermitian p zy rev)
    (ad.product p (pair_hermitian p yy yy) ax xa)
  exact scale_pairing_left p sy rev (mul_chain p nn (c xa) prod)

theorem scaled_product (anc : Anchor Q e) (c : Abelian Q e f) (a b q : X) :
    ScaledProduct Q e a b q ↔ SquareValue Q e f a ∧ SquareValue Q e f b ∧ Times Q e f a b q := by
  constructor
  · rintro ⟨_,_,_,_,sc,sy,uu,yy,zz⟩
    obtain ⟨_,prod⟩ := p.product uu.1 yy.1
    exact ⟨diagonal_square p anc uu,diagonal_square p anc yy,
      pair_unique p (ray_scaled p c sc sy uu yy prod) zz ▸ prod⟩
  rintro ⟨⟨_,_,adj,nn⟩,sb,prod⟩
  obtain ⟨y,yy,_⟩ := perpendicular_square p anc e sb
  obtain ⟨_,sc⟩ := scale_full p adj.radial e
  obtain ⟨_,sy⟩ := scale_full p adj.radial y
  have uu := square_scale p (p.unit_pair (.inl rfl)) sc adj nn
  exact ⟨_,_,_,_,sc,sy,uu,yy,ray_scaled p c sc sy uu yy prod⟩

#print axioms PerpendicularSum
#print axioms ScaledProduct
#print axioms perpendicular_sum
#print axioms ray_scaled
#print axioms scaled_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
