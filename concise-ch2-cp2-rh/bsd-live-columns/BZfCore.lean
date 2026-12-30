import BZfClassify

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

/-- Both statements use the unmodified divisor row. The prime divisor
    is arbitrary in the first statement, as are both lists in the second. -/
def BZfCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∀ n m c x j d t u y l p, rc_count Q e o n → ¬ SameRow Q n o →
      BZdCross Q e o n m c x j d t u y l G → CountPrime Q e o p → CountDvd Q e o p t →
      BZfColumn Q e o A B i n p u y G) ∧
    ∀ r, rc_count Q e o r → ¬ SameRow Q r o →
    ∀ j l F R, BCuList Q e o A B j F → BCuList Q e o A B l R → IntrinsicSum Q j l i →
    ∃ s q J, IntrinsicSum Q s q i ∧ BCuList Q e o A B q J ∧
      (∀ x y, J x y ↔ F x y ∧ R x y) ∧
      (SameRow Q q o ↔ ∀ x y, F x y → ¬ R x y) ∧
      ∀ a, BZfMute Q e o A B i r (fun x y => F x y ∨ R x y) G a ↔
        BOFades Q e o (BUCoeff Q e o A B h) i ∨ ¬ SameRow Q a s

theorem bzf_core (w : rw_marked Q e o f M D P) : BZfCore Q e o := by
  intro A B h hA hB mask nh i G path
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ => bzf_cross w hA hB mask path,
    fun _ hr nr _ _ _ _ => bzf_classify w hA hB mask nh path hr nr⟩

#print axioms BZfCore
#print axioms bzf_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
