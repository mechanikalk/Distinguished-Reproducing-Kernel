import BHsReturn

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

/-- Read one difference on the same positive inputs. -/
def BGeAdd (Q : X → X → Prop) (e o : X) (F G H : X → X → Prop) : Prop :=
  ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
    F n x → G n y → H n z → IntrinsicSum Q x y z

def BGeMul (Q : X → X → Prop) (e o a : X) (F G : X → X → Prop) : Prop :=
  ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o → F n x → G n y → am_mul Q e o a x y

/-- The residual is the difference b F - a. -/
def BGeResidual (Q : X → X → Prop) (e o a b : X) (F R : X → X → Prop) : Prop :=
  ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
    F n x → R n y → am_mul Q e o b x z → IntrinsicSum Q y a z

/-- Clear the proposed contribution a/b before testing the residual
    by the original double sum. -/
def BGeRate (Q : X → X → Prop) (e o a b : X) (F : X → X → Prop) : Prop :=
  ∃ R, BOData Q e o R ∧ BOThin Q e o R ∧ BGeResidual Q e o a b F R

#print axioms BGeAdd
#print axioms BGeMul
#print axioms BGeResidual
#print axioms BGeRate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
