import HNRead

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

/-- Synchronize the old word and the reading on one copy. Both
    must use the same covers in the same order with the same p. -/
def HNOrder (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q : X)
    (W : X → X → X → (X → X → X → Prop) → Prop) {γ : Type} (Λ : γ → Prop) (δ : γ → γ)
    (R : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop) : Prop :=
  ∀ U : X → (X → X → X → (X → X → X → Prop) → Prop) →
    ((γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop) → Prop,
    (∀ p b, CoverStep Q e (Gaussian Q e o i) e b → am_mul Q e o p e b →
      U b (fun d x y C => C = WeakEdge Q e o K L d p x y) (HNMove Q e o Λ δ p)) →
    (∀ a T S p b, U a T S → CoverStep Q e (Gaussian Q e o i) a b →
      am_mul Q e o p a b → U b (fun d => AppendEdge Q e o K L d p (T d))
        (HNThen S (HNMove Q e o Λ δ p))) →
    U q W R

theorem hn_order_word (order : HNOrder Q e o K L i q W Λ δ L₀) :
    HKWord Q e o K L i q W := by
  intro U base step
  exact order (fun q W _ => U q W) base (fun a T _ p b => step a T p b)

theorem hn_order_start (cov : CoverStep Q e (Gaussian Q e o i) e b) (pe : am_mul Q e o p e b) :
    HNOrder Q e o K L i b (fun d x y C => C = WeakEdge Q e o K L d p x y) Λ δ
      (HNMove Q e o Λ δ p) :=
  fun _ base _ => base p b cov pe

theorem hn_order_append (order : HNOrder Q e o K L i q W Λ δ L₀)
    (cov : CoverStep Q e (Gaussian Q e o i) q b) (pq : am_mul Q e o p q b) :
    HNOrder Q e o K L i b (fun d => AppendEdge Q e o K L d p (W d)) Λ δ
      (HNThen L₀ (HNMove Q e o Λ δ p)) :=
  fun U base step => step q W L₀ p b (order U base step) cov pq

#print axioms HNOrder
#print axioms hn_order_word
#print axioms hn_order_start
#print axioms hn_order_append
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
