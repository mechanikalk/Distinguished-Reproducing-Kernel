import HQReturn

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
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {U V χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

/-- Use precisely the old index sum and oriented pairing. -/
def HRPair (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (φ ψ : α → X) (m : X) : Prop :=
  F (fun i => ap_value Q e o (φ i) (ψ i)) m

/-- Test the response and input against the very same graph trial.
    The final summand is the reading of a supplied table. -/
def HRTest (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (z : X) (U φ ρ ψ σ : α → X) (s : X) : Prop :=
  ∃ a m b n t, HRPair Q e o F ρ σ a ∧ HRPair Q e o F φ ψ m ∧
    am_mul Q e o z m b ∧ HRPair Q e o F U ψ n ∧
    IntrinsicSum Q a b t ∧ IntrinsicSum Q t n s

/-- A trial with two boundary readings and a source at each position.
    Tests still range over all inputs of the graph. -/
def HRSide (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (A : X → X → (α → X) → (α → X) → Prop)
    (z : X) (U : α → X) (x h y j : X) (φ ρ : α → X) : Prop :=
  Aligned Q e x ∧ Aligned Q e h ∧ Aligned Q e y ∧ Aligned Q e j ∧
    A x y φ ρ ∧ HKAxis Q e I φ ∧
    ∀ ξ η ψ σ, A ξ η ψ σ → ∃ s l r, HRTest Q e o F z U φ ρ ψ σ s ∧
      ap_value Q e o h ξ l ∧ ap_value Q e o j η r ∧ IntrinsicSum Q l s r

/-- Existence is required at all incoming pairs and all supplied tables. -/
def HRDrive (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  ∀ z U x h, Aligned Q e z → HKAxis Q e I U → Aligned Q e x → Aligned Q e h →
    ∃ y j φ ρ, HRSide Q e o I F A z U x h y j φ ρ

#print axioms HRPair
#print axioms HRTest
#print axioms HRSide
#print axioms HRDrive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
