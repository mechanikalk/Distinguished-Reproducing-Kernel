import HNReturn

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

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : X → X → X → X → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

/-- Keep the midpoint position. The two boundary readings there
    can differ by the supplied reading c. -/
def HQRun (Q : X → X → Prop) (o : X) (R : X → X → X → X → Prop) (q c y j : X) : Prop :=
  ∃ x h r, R o q x h ∧ IntrinsicSum Q r c h ∧ R x r y j

/-- Compare the final position with the initial blank, and the
    outgoing boundary reading with the negative adjoint of the input. -/
def HQEnd (Q : X → X → Prop) (e o q y j : X) : Prop :=
  SameRow Q y o ∧ ∃ s, am_star Q e o q s ∧ IntrinsicSum Q s j o

def HQRead (Q : X → X → Prop) (e o : X) (R : X → X → X → X → Prop) (q c : X) : Prop :=
  ∃ y j, HQRun Q o R q c y j ∧ HQEnd Q e o q y j

#print axioms HQRun
#print axioms HQEnd
#print axioms HQRead
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
