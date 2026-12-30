import BZaModel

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

/-- A common radius at every positive endpoint, with a second radius
    after b. Both estimates concern exactly the same signed total. -/
def BZbBand (Q : X → X → Prop) (e o k r d b : X) (G : X → X → Prop) : Prop :=
  ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → BOTotal Q e o G n x →
    BEBox Q e o k r n x ∧ (Within Q e o b n → BEBox Q e o k d n x)

/-- Each restored column adds a single unit to both radii.
    The final cap is fixed before the omitted prime is known. -/
def BZbStep (Q : X → X → Prop) (e o u : X) (F G : X → X → Prop) : Prop :=
  ∀ k r s d j b, rc_count Q e o k → rc_count Q e o r → rc_count Q e o d →
    IntrinsicSum Q r e s → IntrinsicSum Q d e j → Within Q e o s u →
    BZbBand Q e o k r d b G → BZbBand Q e o k s j b F

#print axioms BZbBand
#print axioms BZbStep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
