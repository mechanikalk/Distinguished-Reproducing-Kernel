import ParticleJointRead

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

/-- Six simultaneous examples including the independent zero test.
    This is a certificate to be constructed, never an input at return. -/
def JointWitnesses (Q : X → X → Prop) (e o r t g h : X) (K L : X → X → X → Prop)
    (R' S' : X → X → Prop) : Prop :=
  ∃ x H' F' B' A' D' U',
    let hit := fun j p J' => JointMode Q e o K R' S' j p J' ∧ J' x e ∧ ResolvedLine Q e o K L J'
    hit o r H' ∧ hit e e F' ∧ hit r r B' ∧ hit r g A' ∧ hit t h D' ∧ hit t e U' ∧
    (¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧ FrameZeros Q e o B' ∧
    (¬ FrameZeros Q e o A') ∧ (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U'

#print axioms JointWitnesses
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
