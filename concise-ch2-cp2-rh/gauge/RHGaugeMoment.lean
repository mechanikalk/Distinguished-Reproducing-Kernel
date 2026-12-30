import RHProjectorLaws
import RHPolarContrastNode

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
variable {K L : X → X → X → Prop} {sign : Bool}

variable {g h : X} {U V W Z : X × X}
variable {A B : (X × X) → (X × X) → Prop} {R : X → X → Prop}

/-- The infinitesimal skew identity on the whole homogeneous pairing.
    Totality of the operator is a separate property. -/
def GaugeSkew (Q : X → X → Prop) (e o : X) (sign : Bool)
    (A : (X × X) → (X × X) → Prop) :=
  ∀ U V W Z a b, A U V → A W Z → hs_form Q e o sign V W a →
    hs_form Q e o sign U Z b → IntrinsicSum Q a b o

/-- The signed moment m at a nonisotropic representative U, measured
    without division by the equation m h(U,U) = i h(AU,U). -/
def GaugeMoment (Q : X → X → Prop) (e o : X) (sign : Bool) (i : X)
    (A : (X × X) → (X × X) → Prop) (U : X × X) (m : X) :=
  ∃ V d a b, A U V ∧ hs_form Q e o sign U U d ∧ ¬ SameRow Q d o ∧
    hs_form Q e o sign V U a ∧ am_mul Q e o i a b ∧ am_mul Q e o m d b

#print axioms GaugeSkew
#print axioms GaugeMoment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
