import HNExact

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

/-- At an endpoint the order may vary. On each particular order the
    test asks only for an eigenpair of the determined action. -/
def HNEndpoint (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q h : X) : Prop :=
  ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
    (A : X → X → (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))),
    HKWord Q e o K L i q W ∧ HNBuilt Q e o K L i q W I F ι ν A N ∧
    ∃ U V, HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V

theorem hn_endpoint (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (rh : Aligned Q e h) :
    HNEndpoint Q e o K L i q h ↔ HKEndpoint Q e o K L i q h := by
  constructor
  · rintro ⟨W,α,I,F,j,k,A,N,word,built,U,V,ev⟩
    exact ⟨W,α,I,F,j,k,A,word,built.1,U,V,(hn_exact w k' l' hi word built).mp ev⟩
  rintro ⟨W,α,I,F,j,k,A,word,fam,val⟩
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  have mode := (hk_exact w k' l' fam hi ih rh).mp val
  obtain ⟨β,J,G,a,b,B,M,built⟩ := hn_family w k' l' hi word
  exact ⟨W,β,J,G,a,b,B,M,word,built,(hn_mode w k' l' hi built rh ih).mpr mode⟩

theorem hn_trace (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) :
    HNEndpoint Q e o K L i q h ↔ ProbeTrace Q e o K L i d q o :=
  (hn_endpoint w k' l' hi rh).trans (hk_trace w k' l' hi rh ih)

/-- Two orthogonal eigenstates on the very same determined family. -/
def HNBoth (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q h g : X) : Prop :=
  ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
    (A : X → X → (α → X) → (α → X) → Prop)
    (N U V Y Z : (X × (α → X)) × (X × (α → X))) (m : X),
    HKWord Q e o K L i q W ∧ HNBuilt Q e o K L i q W I F ι ν A N ∧
    HMLaw Q e o I F (A o o) N ∧
    HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V ∧
    HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) g Y Z ∧
    ¬ SameRow Q h g ∧ HTPair Q e o F U Y m ∧ SameRow Q m o

theorem hn_both (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (val : HNEndpoint Q e o K L i x h)
    (hh : am_mul Q e o h h q) (gg : am_mul Q e o g g q) (diff : ¬ SameRow Q h g) :
    HNBoth Q e o K L i x h g := by
  obtain ⟨W,α,I,F,j,k,A,N,word,built,U,V,ev⟩ := val
  have fam := built.1
  have seed := built.2.2.2.1
  obtain ⟨vis,old⟩ := (hn_exact w k' l' hi word built).mp ev
  obtain ⟨Y,Z,vy,act,orth⟩ := hk_reflect w k' l' fam.1 fam.2.1 hi vis old hh gg
  obtain ⟨m,pair,blank⟩ := orth diff
  exact ⟨W,α,I,F,j,k,A,N,U,V,Y,Z,m,word,built,hm_law w fam.1.1 (hk_total w fam.1) seed.1,
    ev,(hn_exact w k' l' hi word built).mpr ⟨vy,act⟩,diff,pair,blank⟩

#print axioms HNEndpoint
#print axioms hn_endpoint
#print axioms hn_trace
#print axioms HNBoth
#print axioms hn_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
