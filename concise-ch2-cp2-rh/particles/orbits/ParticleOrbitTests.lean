import ParticleLineReturn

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

/-- Compare two complete section readings after a simultaneous
    motion, allowing a single nonzero scalar at every input. -/
def SharedRay (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (F' G' : X → X → Prop) : Prop :=
  ∃ R' a, TableAction K R' ∧ TableAction L R' ∧ ¬ SameRow Q a o ∧
    ∀ x y u v, R' x y → F' x u → G' y v → am_mul Q e o a u v

/-- Can a complete perpendicular pair of unit labels both
    have blank readings on this section? -/
def FrameZeros (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) : Prop :=
  ∃ u v, PlaneFrame Q e o e u v ∧ F' u o ∧ F' v o

/-- Use the same stabilizer test as UnitLine at a variable point.
    The scalar unit of both tables stays unchanged. -/
def LineAt (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (u : X) (F' : X → X → Prop) : Prop :=
  ∀ R', TableAction K R' → TableAction L R' → R' u u → ∃ h, MotionGain Q e o R' F' h

#print axioms SharedRay
#print axioms FrameZeros
#print axioms LineAt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
