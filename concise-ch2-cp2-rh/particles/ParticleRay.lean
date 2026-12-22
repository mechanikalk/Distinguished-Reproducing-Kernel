import RHLattice
import RHSectionSpan
import ThermalPowers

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

/-- Value of the two parity pairs after a scalar displacement.
    The four entries are unrestricted, including zero. -/
def RayValue (Q : X → X → Prop) (e o s a b c d z : X) : Prop :=
  ∃ t u v g h k, am_mul Q e o s s t ∧ am_mul Q e o t c u ∧ am_mul Q e o t d v ∧
    IntrinsicSum Q a u g ∧ IntrinsicSum Q b v h ∧ am_mul Q e o s h k ∧ IntrinsicSum Q g k z

#print axioms RayValue
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
