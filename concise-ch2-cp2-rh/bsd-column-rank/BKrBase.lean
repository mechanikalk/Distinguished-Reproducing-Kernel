import BCdBound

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- All columns use the same gap and the same layer. The size
    comparison includes the next layer index. -/
def BKrGood (Q : X → X → Prop) (e o h : X) (G : X → X → Prop) (j a s t : X) : Prop :=
  ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
    ¬ CountDvd Q e o p h ∧ (∀ u, IntrinsicSum Q j j u → Within Q e o u p) ∧
    ∀ k d y x z, rpow_at Q e o p k d → ¬ SameRow Q k o → G d y →
      am_mul Q e o s y x → am_mul Q e o a d z → Box Q e o x z

/-- Clear N u = l (d + y + A) at an input with layer value y
    and next layer value A on the matching omitted power. -/
def BKrPay (Q : X → X → Prop) (e o l N d y A u : X) : Prop :=
  ∃ s t z, IntrinsicSum Q d y s ∧ IntrinsicSum Q s A t ∧
    am_mul Q e o l t z ∧ am_mul Q e o N u z

/-- Both columns have the same exponent. Only positive powers
    surviving the exclusion can contribute. -/
def BKrCredit (Q : X → X → Prop) (e o A B : X) (G : X → X → Prop) (r t l d u : X) : Prop :=
  ((¬ BNpPower Q e o d ∨ ¬ BSpAvoid Q e o t d) ∧ SameRow Q u o) ∨
    (BSpAvoid Q e o t d ∧ ∃ p k y b v N, CountPrime Q e o p ∧
      rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧
      rpow_at Q e o r k b ∧ BODiv Q e o G b v ∧ BUCount Q e o A B p N ∧
      ((¬ CountDvd Q e o N l ∧ SameRow Q u o) ∨
        (CountDvd Q e o N l ∧ BKrPay Q e o l N d y v u)))

#print axioms BKrGood
#print axioms BKrPay
#print axioms BKrCredit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
