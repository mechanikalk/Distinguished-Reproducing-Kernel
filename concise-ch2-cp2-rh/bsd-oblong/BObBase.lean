import BRootReturn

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

/-- At the cut n+1 = r(r+1), subtract only the first r spacings
    of the divisor scan from its actual signed total. -/
def BObRead (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r z : X) : Prop :=
  ∃ s N n u v, IntrinsicSum Q r e s ∧ am_mul Q e o r s N ∧
    rc_count Q e o n ∧ IntrinsicSum Q n e N ∧ BOTotal Q e o (BODiv Q e o G) n u ∧
    BOScan Q e o (BKAt Q e o G n) o r v ∧ IntrinsicSum Q v z u

/-- Adjacent cuts on the same reading. Both the difference z and its
    factor c = r(r+1)(r+2) are measured in the original rows. -/
def BObEdge (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r c z : X) : Prop :=
  ∃ s t N R T x y a b,
    IntrinsicSum Q r e s ∧ IntrinsicSum Q s e t ∧ am_mul Q e o r s N ∧
    am_mul Q e o N t c ∧ am_mul Q e o r r R ∧ am_mul Q e o t t T ∧
    BObRead Q e o G r x ∧ BObRead Q e o G s y ∧
    am_mul Q e o T x a ∧ am_mul Q e o R y b ∧ IntrinsicSum Q a z b

/-- Test the signed difference against its forced scale c r². -/
def BObSmall (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ a, rc_count Q e o a ∧
      ∀ r c z u R b, rc_count Q e o r → ¬ SameRow Q r o → Within Q e o a r →
        BObEdge Q e o G r c z → am_mul Q e o k z u → am_mul Q e o r r R →
        am_mul Q e o c R b → Box Q e o u b

#print axioms BObRead
#print axioms BObEdge
#print axioms BObSmall
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
