import ThermalRawChord
import ThermalModeGeometry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A trial slope is tested on the two sides of a pair of radii.
    Incoming changes must cost at most the slope times every upper
    endpoint. Outgoing changes must cost at least the slope times
    every lower endpoint. No value for the slope is supplied by
    the anchor and no scalar entropy needs to exist. -/
def EntropyTangent (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s c p q A G v : X) : Prop :=
  (∀ S y z i j B H R J l u, ModeGeometry Q e o K L r s S y z i j B H R →
    ro_positive Q e o S → ro_less Q e o i p → RawChord Q e o r c q A G j B H J l u →
    ∃ b, am_mul Q e o v u b ∧ RadialLe Q e o J b) ∧
  (∀ S y z i j B H R J l u, ModeGeometry Q e o K L r s S y z i j B H R →
    ro_positive Q e o S → ro_less Q e o p i → RawChord Q e o r c j B H q A G J l u →
    ∃ a, am_mul Q e o v l a ∧ RadialLe Q e o a J)

#print axioms EntropyTangent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
