import BZbModel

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- A bound on the signed first sum at one positive endpoint. -/
def BZcSize (Q : X → X → Prop) (e o j s c n x : X) : Prop :=
  ∃ a u v z, rc_count Q e o a ∧ Box Q e o x a ∧
    rpow_at Q e o a j u ∧ rpow_at Q e o n s v ∧
    am_mul Q e o c v z ∧ Within Q e o u z

def BZcBand (Q : X → X → Prop) (e o j s c : X) (G : X → X → Prop) : Prop :=
  ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → BOScan Q e o G o n x →
    BZcSize Q e o j s c n x

/-- The coefficient bound b at a delay d can absorb the factor u. -/
def BZcSafe (Q : X → X → Prop) (e o j s u d b : X) : Prop :=
  ∃ y z r, am_mul Q e o u b y ∧ rpow_at Q e o y j z ∧
    rpow_at Q e o d s r ∧ Within Q e o z r

/-- All three terms in the two existing recurrences share a prime. -/
def BZcPrime (Q : X → X → Prop) (e o j s u p a : X) : Prop :=
  ∃ b d, rc_count Q e o b ∧ Box Q e o a b ∧ am_mul Q e o p p d ∧
    BZcSafe Q e o j s u p b ∧ BZcSafe Q e o j s u d p ∧ BZcSafe Q e o j s u p e

#print axioms BZcSize
#print axioms BZcBand
#print axioms BZcSafe
#print axioms BZcPrime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
