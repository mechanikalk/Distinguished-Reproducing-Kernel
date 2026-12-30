import ParticleMetricReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Test a starting section by its existing measurements. Use
    the unit mean to distinguish representatives on the same line.
    Neither an endpoint coefficient nor a desired angle parameter
    is supplied. -/
def CyclicAxis (Q : X → X → Prop) (e o r t : X) (K : X → X → X → Prop)
    (x y z : X) (R' T' H' : X → X → Prop) : Prop :=
  PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
    SectionMove T' H' H' ∧ (∃ V', SplitMotion Q K H' V') ∧
    ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧ ColumnPair Q e o K r H' I' o

#print axioms CyclicAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
