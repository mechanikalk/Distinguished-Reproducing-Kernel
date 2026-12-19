import HNRead
import HNGap
import HNFuture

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

variable {Δ : ((X × (α → X)) × (X × (α → X))) →
    ((X × (α → X)) × (X × (α → X))) → Prop}

/-- The first slot as read by the unit in a given place. -/
def HNInput (Q : X → X → Prop) (e o : X) {α : Type} (j : α)
    (Δ : ((X × (α → X)) × (X × (α → X))) →
    ((X × (α → X)) × (X × (α → X))) → Prop) (c : X) : Prop :=
  ∃ U V x y, Δ U V ∧ am_mul Q e o U.1.1 (U.1.2 j) x ∧
    am_mul Q e o V.1.1 (V.1.2 j) y ∧ HNGap Q e o x y c

/-- The second slot read at a given place after one step. -/
def HNOutput (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (j : α)
    (Δ : ((X × (α → X)) × (X × (α → X))) →
    ((X × (α → X)) × (X × (α → X))) → Prop) (c : X) : Prop :=
  ∃ U V x y, HNForward Q e o F R Δ U V ∧ am_mul Q e o U.2.1 (U.2.2 j) x ∧
    am_mul Q e o V.2.1 (V.2.2 j) y ∧ HNGap Q e o x y c

/-- Difference of input pairings against an actual table. -/
def HNRead (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (φ : α → X)
    (Δ : ((X × (α → X)) × (X × (α → X))) →
    ((X × (α → X)) × (X × (α → X))) → Prop) (c : X) : Prop :=
  ∃ U V a b, Δ U V ∧ HTRead Q e o F U.1 (e,φ) a ∧
    HTRead Q e o F V.1 (e,φ) b ∧ IntrinsicSum Q b c a

/-- Advance the two families twice, retaining every presentation. -/
def HNTwice (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop)
    (Δ : ((X × (α → X)) × (X × (α → X))) →
    ((X × (α → X)) × (X × (α → X))) → Prop) :=
  HNForward Q e o F R (HNForward Q e o F R Δ)

#print axioms HNInput
#print axioms HNOutput
#print axioms HNRead
#print axioms HNTwice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
