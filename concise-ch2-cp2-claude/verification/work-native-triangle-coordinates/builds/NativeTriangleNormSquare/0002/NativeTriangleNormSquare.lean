import NativeTriangleBase

/-! The phase has unit norm and zero trace. This eliminates the two
cross terms and identifies the adjoint norm with a sum of squares. -/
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


def CartesianNorm (Q : X → X → Prop) (e f a b n : X) :=
  ∃ r s, Times Q e f a a r ∧ Times Q e f b b s ∧ Plus Q e f r s n

theorem CartesianNorm.single (p : Spine Q e f o) (k : CartesianNorm Q e f a b n)
    (l : CartesianNorm Q e f a b m) : n=m := by
  obtain ⟨_,_,aa,bb,h⟩ := k
  obtain ⟨_,_,aa',bb',g⟩ := l
  obtain rfl := p.incidence.rays.single aa aa'
  obtain rfl := p.incidence.rays.single bb bb'
  exact p.incidence.single p.moves h g

theorem Cartesian.norm_value (p : Spine Q e f o) (ax : Cartesian Q e f i x a b) :
    AxisValue Q e (CartesianNorm Q e f a b) := by
  obtain ⟨_,aa⟩ := p.product ax.realPart.1 ax.realPart.1
  obtain ⟨_,bb⟩ := p.product ax.imagPart.1 ax.imagPart.1
  obtain ⟨n,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis aa) (product_axis bb)
  have k : CartesianNorm Q e f a b n := ⟨_,_,aa,bb,sum⟩
  exact ⟨_,sum.1,k,fun _ g => CartesianNorm.single p g k⟩

theorem Cartesian.norm_zero (p : Spine Q e f o) (ax : Cartesian Q e f i x a b)
    (k : CartesianNorm Q e f a b n) : n=o ↔ a=o ∧ b=o := by
  constructor
  · intro hn
    obtain ⟨_,_,aa,bb,sum⟩ := k
    obtain ⟨ha,hb⟩ := anisotropic p ax.realPart ax.imagPart aa bb sum (hn.symm ▸ p.origin)
    exact ⟨p.pin ha,p.pin hb⟩
  rintro ⟨rfl,rfl⟩
  have zz := p.times_zero_left (zero_axis p.origin)
  exact k.single p ⟨_,_,zz,zz,(Seed.moves p.incidence p.moves).plus_zero
    (zero_axis p.origin) p.origin⟩

theorem Cartesian.norm_central (p : Spine Q e f o) (m : NormsCentral Q e f)
    (q : AxialPhase Q e f o i) (ax : Cartesian Q e f i x a b)
    (k : CartesianNorm Q e f a b n) : ∃ y, Adjoint Q e f x y ∧ Times Q e f x y n := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨j,adj,ij,zero⟩ := q
  obtain ⟨_,_,aa,bb,sum⟩ := k
  obtain ⟨u,ib,au⟩ := ax.value
  obtain ⟨v,bj⟩ := p.product ax.imagPart.1 adj.1
  have uv := square_combine p m ax.imagPart ij bb ib bj
    (p.unit_left (product_axis bb))
  have nz := p.right_dist zero ib (fixed_centre p m ax.imagPart bj) (p.times_zero_left ax.imagPart.1)
  obtain ⟨y,av⟩ := ops.sum_exists p.origin ax.realPart.1 (product_axis bj)
  have star := ax.realPart.add p (adj.product p ax.imagPart ib bj) au av
  obtain ⟨_,au'⟩ := p.product ax.realPart.1 (product_axis ib)
  obtain ⟨_,av'⟩ := p.product ax.realPart.1 (product_axis bj)
  have cross := p.left_dist nz au' av' (p.times_zero_right ax.realPart.1)
  obtain ⟨_,xa⟩ := p.product ax.radial ax.realPart.1
  obtain ⟨_,xv⟩ := p.product ax.radial (product_axis bj)
  obtain ⟨_,xy⟩ := p.product ax.radial star.1
  have total := p.plus_medial sum cross (p.right_dist au aa (fixed_centre p m ax.realPart au') xa)
    (ops.commute p.origin (p.right_dist au av' uv xv)) (p.left_dist av xa xv xy)
  exact ⟨_,star,ops.single p.origin total (ops.plus_zero sum.1 p.origin) ▸ xy⟩

theorem Cartesian.norm (p : Spine Q e f o) (c : Abelian Q e f)
    (q : AxialPhase Q e f o i) (ax : Cartesian Q e f i x a b)
    (k : CartesianNorm Q e f a b n) : ∃ y, Adjoint Q e f x y ∧ Times Q e f x y n :=
  ax.norm_central p (fun _ _ _ h => c h) q k

#print axioms CartesianNorm
#print axioms CartesianNorm.single
#print axioms Cartesian.norm_value
#print axioms Cartesian.norm_zero
#print axioms Cartesian.norm_central
#print axioms Cartesian.norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
