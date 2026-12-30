import BYxModel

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Compare the actual marked scan with the total at the same depth
    after one more prime is omitted. -/
def BYyChange (Q : X → X → Prop) (e o A B p k : X)
    (F G H : X → X → Prop) (n δ : X) : Prop :=
  ∃ u v, BMvRead Q e o A B p k F G n u ∧ BOTotal Q e o H n v ∧ IntrinsicSum Q v δ u

/-- The observed difference has exactly q copies of the same stride.
    The equivalence includes existence for each observed stride. -/
def BYyCopies (Q : X → X → Prop) (e o A B p k : X)
    (F G H : X → X → Prop) (q : X) : Prop :=
  ∀ n δ, rc_count Q e o n → ¬ SameRow Q n o →
    (BYyChange Q e o A B p k F G H n δ ↔
      ∃ y, BKAt Q e o G n p y ∧ am_mul Q e o q y δ)

def BYyBounded (Q : X → X → Prop) (e o : X) (R : X → X → Prop) : Prop :=
  ∃ b c, rc_count Q e o b ∧ rc_count Q e o c ∧
    ∀ n δ, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → R n δ → Box Q e o δ c

def BYySmall (Q : X → X → Prop) (e o : X) (R : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n δ y z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      R n δ → am_mul Q e o m δ y → am_mul Q e o n n z → Box Q e o y z

#print axioms BYyChange
#print axioms BYyCopies
#print axioms BYyBounded
#print axioms BYySmall
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
