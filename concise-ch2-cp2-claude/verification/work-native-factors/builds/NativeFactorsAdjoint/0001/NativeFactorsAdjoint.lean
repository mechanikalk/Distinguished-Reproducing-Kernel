import NativeFactorsSettle
import NativeFactorsRank

/-! The two deflections obtained by reversing the arguments are adjoint, even before scalar commutation. -/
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

variable (p : Spine Q e f o)
include p

theorem deflection_pair (d : Deflect Q e x y w u) (t : Deflect Q e y x k j)
    (g : Projective.pairing Q e u k a) : Projective.pairing Q e w j a := by
  obtain ⟨_,_,wy,v,s⟩ := (deflect_iff p).mp d
  obtain ⟨_,c,kx,b,h⟩ := (deflect_iff p).mp t
  obtain ⟨_,_,xk,_⟩ := pair_value p x k
  obtain ⟨_,_,yw,_⟩ := pair_value p y w
  obtain ⟨_,_,wk,_⟩ := pair_value p w k
  obtain ⟨_,l⟩ := p.product wy.1 xk.1
  obtain ⟨_,r⟩ := p.product kx.1 yw.1
  have bk := scale_pairing_left p b yw r
  obtain ⟨_,_,wb,_⟩ := pair_value p w c
  have ad := (pair_hermitian p kx xk).product p (pair_hermitian p yw wy) r l
  have eq := adjoint_unique p (pair_hermitian p bk wb) ad
  obtain ⟨_,plus⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin wk.1 (product_axis l)
  obtain rfl := pair_unique p g (add_first p s wk (scale_pairing_left p v xk l) plus)
  exact add_second p h wk (eq ▸ wb) plus

theorem null_basis (a : Projective.pairing Q e e k o)
    (b : Projective.pairing Q e f k o) : Origin Q k := by
  have vanish {w : X} (nw : ¬ Origin Q w) (h : Projective.pairing Q e w k o) :
      Same Q w o k := by
    obtain ⟨_,_,g,_⟩ := pair_value p k w
    obtain rfl := adjoint_unique p (pair_hermitian p h g) (adjoint_zero p)
    exact fun t r => ⟨fun j => (p.origin _ j).elim,
      fun j => ((Reproduction.silent_iff p nw).mpr g t r j).elim⟩
  exact fun t h => p.origin _ ((p.separate (vanish p.unit a) (vanish p.upright b) t).mpr h)

#print axioms deflection_pair
#print axioms null_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
