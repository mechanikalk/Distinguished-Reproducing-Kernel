import ParticleSquareReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare the sum of the two squared magnitudes with one
    reading. This only refers to recovered scalar operations. -/
def JointNorm (Q : X → X → Prop) (e o a b n : X) : Prop :=
  ∃ p q, NormAt Q e o a p ∧ NormAt Q e o b q ∧ IntrinsicSum Q p q n

/-- At each point compare the actual diagonal with the sum of
    the two output norms there. No comparison between different
    points, scaling response, or relation between F and G occurs. -/
def DiagonalPair (Q : X → X → Prop) (e o : X) (F' G' : X → X → Prop) : Prop :=
  ∀ x a b, F' x a → G' x b → ∃ n, JointNorm Q e o a b n ∧ ap_value Q e o x x n

#print axioms JointNorm
#print axioms DiagonalPair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
