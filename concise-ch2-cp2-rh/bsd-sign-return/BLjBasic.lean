import BPyTail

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- No negative entry through exponent a on this prime column, including exponent zero. -/
def BLjClear (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (p a : X) : Prop :=
  ∀ k d x, rpow_at Q e o p k d → Within Q e o k a → G d x → rc_count Q e o x

/-- A lower bound between consecutive readings, up to the given exponent. -/
def BLjGrow (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (p i a : X) : Prop :=
  ∀ k d x, rpow_at Q e o p k d → Within Q e o k a → G d x → rc_count Q e o x ∧
    ∀ j b y u, IntrinsicSum Q k e j → Within Q e o j a →
      am_mul Q e o p d b → G b y → am_mul Q e o i x u → Within Q e o u y

#print axioms BLjClear
#print axioms BLjGrow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
