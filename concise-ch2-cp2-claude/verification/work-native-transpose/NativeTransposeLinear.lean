import NativeTranslationDual

/-! Additivity of the first slot and the norm at every image of the pivot. Both keep the products ordered. -/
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

theorem add_first (s : IntrinsicSum Q x y z) (l : Projective.pairing Q e x w a)
    (r : Projective.pairing Q e y w b) (t : Plus Q e f a b c) :
    Projective.pairing Q e z w c := by
  obtain ⟨_,probe,h⟩ := s
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,gz⟩ := p.cover z
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨u,v⟩ := p.incidence.sum_coords p.moves probe gx gy gz h
  obtain ⟨_,i⟩ := adjoint_exists p gw.1
  obtain ⟨_,j⟩ := adjoint_exists p gw.2.1
  obtain ⟨_,xi⟩ := p.product gx.1 i.1
  obtain ⟨_,xj⟩ := p.product gx.2.1 j.1
  obtain ⟨_,yi⟩ := p.product gy.1 i.1
  obtain ⟨_,yj⟩ := p.product gy.2.1 j.1
  obtain ⟨_,zi⟩ := p.product gz.1 i.1
  obtain ⟨_,zj⟩ := p.product gz.2.1 j.1
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,lhs⟩ := m.sum_exists p.origin (product_axis xi) (product_axis xj)
  obtain ⟨_,rhs⟩ := m.sum_exists p.origin (product_axis yi) (product_axis yj)
  obtain rfl := pair_unique p l (pair_grid p gx gw i j xi xj lhs)
  obtain rfl := pair_unique p r (pair_grid p gy gw i j yi yj rhs)
  exact pair_grid p gz gw i j zi zj
    (p.plus_medial (p.right_dist u xi yi zi) (p.right_dist v xj yj zj) lhs rhs t)

theorem normal_pair (anc : Anchor Q e) (n : Normal Q x) : Projective.pairing Q e x x e := by
  obtain ⟨u,b,ho,s,k⟩ := n
  obtain rfl := p.pin ho
  obtain ⟨_,rb,v,_⟩ := pair_value p b x
  obtain ⟨_,rx,t,_⟩ := pair_value p x x
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,add⟩ := m.sum_exists p.origin rb rx
  have eq := pair_unique p (add_first p s v t add) (origin_pair p x)
  obtain ⟨_,h,neg⟩ := (anchor_edge p.incidence p.moves anc rb).mp ((pair_hit p v).mp k)
  have e' := m.cancel p.origin (eq ▸ add) (m.commute p.origin (p.pin h ▸ neg))
  exact e' ▸ t

theorem image_norm (anc : Anchor Q e) (d : Bridge Q Q D) (m : D e g) :
    Projective.pairing Q e g g e := by
  apply normal_pair p anc
  obtain ⟨_,_,h,_,s,k⟩ := anc
  exact normal_image d m ⟨_,_,h,s,k⟩

#print axioms add_first
#print axioms normal_pair
#print axioms image_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
