import BXzBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- From a²=c and a c=d the square of d is the cube of c. -/
theorem bxz_twelfth (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (dd : am_mul Q e o d d t) : hs_cube Q e o c t := by
  have ac := bxz_cube w ch
  have aa := ch.2.2.2.2.1
  have ax := ad_axis w ch.2.2.2.2.2.2.1
  obtain ⟨j,cc,_⟩ := am_total w ax c
  obtain ⟨_,cj,_⟩ := am_total w ax j
  exact ⟨j,cc,am_move w cj am_refl am_refl
    (am_congr w (aq_quad w aa cc ac ac cj) dd am_refl am_refl)⟩

/-- Read the mask again on the transformed equation. No putative
    bad prime or supplementary omission is specified. -/
theorem bxz_mask (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (mask : BUMask Q e o A B h) (dd : am_mul Q e o d d t)
    (tt : am_mul Q e o t t s) (sh : am_mul Q e o s h g) : BUMask Q e o E J g := by
  obtain ⟨n,q,j,k,x,y,i,l,u,v,z,two,en,nn,cube,Ax,By,jx,ky,il,uu,qv,nz⟩ := mask
  have hc := bxz_twelfth w ch dd
  obtain ⟨_,_,_,_,_,_,cA,dB⟩ := ch
  obtain ⟨x₁,tx,_⟩ := am_total w (ad_axis w tt) x
  obtain ⟨y₁,ty,_⟩ := am_total w (ad_axis w tt) y
  obtain ⟨i₁,ti,_⟩ := am_total w (ad_axis w tt) i
  obtain ⟨l₁,tl,_⟩ := am_total w (ad_axis w tt) l
  obtain ⟨u₁,tu,_⟩ := am_total w (ad_axis w tt) u
  obtain ⟨v₁,sv,_⟩ := am_total w (ad_axis w sh) v
  obtain ⟨z₁,sz,_⟩ := am_total w (ad_axis w sh) z
  exact ⟨n,q,j,k,x₁,y₁,i₁,l₁,u₁,v₁,z₁,two,en,nn,cube,
    hs_cube_product w hc Ax cA tx,aq_quad w dd By dB dB ty,
    aq_quad w am_one_left jx am_one_left tx ti,aq_quad w am_one_left ky am_one_left ty tl,
    ag_distrib w il ti tl tu,aq_quad w tt uu tu tu sv,
    aq_quad w am_one_left qv am_one_left sv sz,aq_quad w am_one_left nz am_one_left sz sh⟩

#print axioms bxz_twelfth
#print axioms bxz_mask
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
