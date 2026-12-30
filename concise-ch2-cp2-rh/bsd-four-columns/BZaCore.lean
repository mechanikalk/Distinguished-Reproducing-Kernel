import BZaSave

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

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Exact cancellation and the fourth moment over the complete grid,
    followed by the bound and uniform saving on the original coefficients. -/
def BZaCore (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ p x y z i, CountPrime Q e o p →
    rc_count Q e o x → Smaller Q e o x p → rc_count Q e o y → Smaller Q e o y p →
    rc_count Q e o z → Smaller Q e o z p → rc_count Q e o i → Smaller Q e o i p →
    ¬ BZaPair Q x y z i → ∃ s, BZaSum Q e o p (BZaFour Q e o p x y z i) s ∧ SameRow Q s o) ∧
  (∀ p u g i c r x y n, CountPrime Q e o p → IntrinsicSum Q e e u → IntrinsicSum Q u e g →
    am_mul Q e o p p i → am_mul Q e o p i c → am_mul Q e o p c r →
    am_mul Q e o p r x → am_mul Q e o p x y → am_mul Q e o g y n →
    ∃ s, BZaSum Q e o p (BZaPower Q e o p) s ∧ Within Q e o s n) ∧
  (∀ A B h p a b v u g k q z i c m, CountPrime Q e o p →
    Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ CountDvd Q e o p h →
    BUCoeff Q e o A B h p a → am_mul Q e o a a b → am_mul Q e o b b v →
    IntrinsicSum Q e e u → IntrinsicSum Q u e g → IntrinsicSum Q u u k →
    am_mul Q e o k g q → am_mul Q e o k q z → am_mul Q e o p p i →
    am_mul Q e o p i c → am_mul Q e o z c m → Within Q e o v m) ∧
  (∀ A B h r, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → rc_count Q e o r →
    ∃ T, rc_count Q e o T ∧ ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      Within Q e o T p → BUCoeff Q e o A B h p a →
      ∃ c d j, rc_count Q e o c ∧ Box Q e o a c ∧ IntrinsicSum Q c e d ∧
        am_mul Q e o r d j ∧ Within Q e o j p)

theorem bza_core (w : rw_marked Q e o f M D P) : BZaCore Q e o := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p x y z i hp hx xp hy yp hz zp hi ip miss
    obtain ⟨s,read⟩ := bza_exists w hp (bza_times w
      (bza_times w (bza_value w hp hx) (bza_value w hp hy))
      (bza_times w (bza_value w hp hz) (bza_value w hp hi)))
    exact ⟨s,read,bza_unpaired w hp hx xp hy yp hz zp hi ip miss read⟩
  · intro p u g i c r x y n hp two three pp pi pc pr xy vs
    obtain ⟨s,read⟩ := bza_exists w hp (bza_power w hp)
    exact ⟨s,read,bza_upper w hp two three pp pi pc pr xy vs read⟩
  · intro A B h p a b v u g k q z i c m hp hA hB mask keep ab aa bb two three four twelve forty pp pi mp
    exact bza_quartic w hp hA hB mask keep ab aa bb two three four twelve forty pp pi mp
  intro A B h r hA hB mask hr
  exact bza_save w hA hB mask hr

#print axioms BZaCore
#print axioms bza_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
