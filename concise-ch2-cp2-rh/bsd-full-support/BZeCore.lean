import BZeTest
import BZePower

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

/-- The same divisor row is bounded individually, on every polynomial
    support and at every first crossing. The progression may be chosen
    independently of the support and of any marked pair. -/
def BZeCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∃ j s, rc_count Q e o s ∧ IntrinsicSum Q s e j ∧
      (∀ d, rc_count Q e o d → ∃ b, rc_count Q e o b ∧ BZeCost Q e o j s d b e G) ∧
      ∃ a l c, rc_count Q e o l ∧ IntrinsicSum Q j j a ∧ IntrinsicSum Q l e a ∧
        rc_count Q e o c ∧ BZePower Q e o a l c G) ∧
    ∀ k, rc_count Q e o k → BZeUniform Q e o k G ∧ BZeLarge Q e o k G ∧
      ∀ r, rc_count Q e o r → ¬ SameRow Q r o →
        (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZeQuiet Q e o k r G)

theorem bze_core (w : rw_marked Q e o f M D P) : BZeCore Q e o := by
  intro A B h hA hB mask nh i G path
  obtain ⟨j,s,hs,sj,all⟩ := bze_all w hA hB mask nh path
  obtain ⟨v,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨b,hb,cost⟩ := all v (rc_succ (count_one w) ee)
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  refine ⟨⟨j,s,hs,sj,all,bze_power w data hs sj ee hb cost⟩,?_⟩
  intro k hk
  have large := bze_large w hA hB mask nh path hk
  exact ⟨bze_uniform w hA hB mask nh path hk,large,
    fun _ hr nr => bze_test w hA hB mask nh path hr nr large⟩

#print axioms BZeCore
#print axioms bze_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
