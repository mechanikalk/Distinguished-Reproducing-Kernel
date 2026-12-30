import BZaTurn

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

theorem bza_out (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (law : BZaAcross Q e o p F₅) :
    BYzData Q e o (fun i => BZaSum Q e o p (fun a b c d => F₅ a b c d i)) := by
  have h := bza_turn w hp (bza_turn w hp (bza_turn w hp (bza_turn w hp law)))
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  exact h.2 o o o o ho ho ho ho

/-- The extra scan crosses each of the four coefficient scans.
    The comparison is always made for the same signed outputs. -/
theorem bza_exchange (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (law : BZaAcross Q e o p F₅) (data : BZaRows Q e o p G₄)
    (eq : ∀ a b c d s t, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      BYzSum Q e o p (F₅ a b c d) s → G₄ a b c d t → SameRow Q s t)
    (left : BYzSum Q e o p (fun i => BZaSum Q e o p (fun a b c d => F₅ a b c d i)) s)
    (right : BZaSum Q e o p G₄ t) : SameRow Q s t := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have mid := bza_turn w hp law
  have rows := bza_fold w hp data
  have third := bza_turn w hp mid
  have more := bza_fold w hp rows
  have one := bza_pass w hp law data eq
  have two := bza_pass w hp mid rows one
  have three := bza_pass w hp third more two
  exact bza_pass w hp (bza_turn w hp third) (bza_fold w hp more)
    three o o o o s t ho ho ho ho left right

#print axioms bza_out
#print axioms bza_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
