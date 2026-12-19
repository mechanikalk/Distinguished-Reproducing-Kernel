import HNEndpoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {U₀ V₀ Y₀ Z₀ P₀ R₀ T₀ S₀ U₁ V₁ Y₁ Z₁ P₁ R₁ T₁ S₁ U₂ V₂ Y₂ Z₂ : γ → X → Prop}
variable {L₀ L₁ : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop}
variable {𝒞 : (γ → X → Prop) → Prop}

def HNExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q m x h g, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
    am_mul Q e o p p m ∧ am_mul Q e o p m x ∧
    IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧ am_mul Q e o h h q ∧ am_mul Q e o g g q ∧
    HNBoth Q e o K L i p h g ∧ ¬ HNEndpoint Q e o K L i m h ∧ ¬ HNEndpoint Q e o K L i m g ∧
    HNBoth Q e o K L i x h g

theorem hn_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : HNExample Q e o K L i := by
  obtain ⟨p,n,ei,two,norm,atom⟩ := first_atom w hi
  have hp := (prime_iff_atom w hi).mpr atom
  obtain ⟨r,pr,pn⟩ := id norm
  obtain ⟨q,en⟩ := (an_group w).reversible.toProbeSum.total e n
  obtain ⟨m,pp,_⟩ := am_total w (ad_axis w pn) p
  obtain ⟨x,pm,_⟩ := am_total w (ad_axis w pn) m
  obtain ⟨h,g,hg,diff,_,_,hh,gg,_⟩ := ho_roots w k' l' pr pn en
  obtain ⟨first,no,cube⟩ := hk_three w k' l' hi hp norm en hh pp pm
  have other := (hk_three w k' l' hi hp norm en gg pp pm).2.1
  have left := hn_endpoint (q:=m) w k' l' hi (ad_axis w hh)
  have right := hn_endpoint (q:=m) w k' l' hi (ad_axis w gg)
  exact ⟨p,n,q,m,x,h,g,ei,two,hp,norm,en,pp,pm,hg,diff,hh,gg,
    hn_both w k' l' hi ((hn_endpoint w k' l' hi (ad_axis w hh)).mpr first) hh gg diff,
    fun val => no (left.mp val),fun val => other (right.mp val),
    hn_both w k' l' hi ((hn_endpoint w k' l' hi (ad_axis w hh)).mpr cube) hh gg diff⟩

#print axioms HNExample
#print axioms hn_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
