import NativeContactDual

/-! A normalized point on each direction represents every diagonal by a scalar times its adjoint. -/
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
variable {e f i j x y z o a u t : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def SquareValue (Q : X → X → Prop) (e f a : X) :=
  ∃ x u, Adjoint Q e f x u ∧ Times Q e f x u a

theorem square_unit_ray (p : Spine Q e f o) (a : Anchor Q e) (x : X) :
    ∃ u, ¬ Origin Q u ∧ Radial Q u x ∧ Projective.pairing Q e u u e := by
  have n : Direction.Normalized Q e := by
    obtain ⟨_,_,ho,_,s,h⟩ := a
    exact ⟨_,_,ho,s,h⟩
  obtain ⟨u,r,k⟩ := Direction.pull_unit n (p.orbits.transitive x)
  refine ⟨u,?_,r,normal_pair p a k⟩
  obtain ⟨_,_,_,_,h⟩ := k
  exact fun z => z _ (p.symmetric h)

theorem square_scale (p : Spine Q e f o) (unit : Projective.pairing Q e u u e)
    (sc : ProjectiveScale Q e x u y) (d : Adjoint Q e f x t) (m : Times Q e f x t z) :
    Projective.pairing Q e y y z := by
  have yu := scale_pairing_left p sc unit (p.unit_right sc.1)
  obtain ⟨_,_,uy,_⟩ := pair_value p u y
  obtain rfl := adjoint_unique p (pair_hermitian p yu uy) d
  exact scale_pairing_left p sc uy m

theorem diagonal_square (p : Spine Q e f o) (a : Anchor Q e)
    (k : Projective.pairing Q e x x z) : SquareValue Q e f z := by
  obtain ⟨_,n,r,t⟩ := square_unit_ray p a x
  obtain ⟨_,sc⟩ := radial_scale p n r
  obtain ⟨_,d⟩ := adjoint_exists p sc.1
  obtain ⟨_,m⟩ := p.product sc.1 d.1
  exact ⟨_,_,d,pair_unique p (square_scale p t sc d m) k ▸ m⟩

theorem square_sum (p : Spine Q e f o) (a : Anchor Q e)
    (l : SquareValue Q e f x) (r : SquareValue Q e f y) (s : Plus Q e f x y z) :
    SquareValue Q e f z := by
  obtain ⟨_,_,d,m⟩ := l
  obtain ⟨_,_,k,b⟩ := r
  obtain ⟨_,g⟩ := p.incidence.make p.moves d.radial k.radial
  exact diagonal_square p a (pair_grid p g g d k m b s)

#print axioms SquareValue
#print axioms square_unit_ray
#print axioms square_scale
#print axioms diagonal_square
#print axioms square_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
