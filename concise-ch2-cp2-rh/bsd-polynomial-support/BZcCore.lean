import BZcTests
import BZcFailure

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

/-- The discarded primes can include any previously fixed exceptions.
    All the bounds, tests and loss calculations use that same choice. -/
def BZcCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
  ∀ k g, rc_count Q e o k → ¬ SameRow Q k o → rc_count Q e o g → ¬ SameRow Q g o →
    ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r → ¬ CountDvd Q e o p g) ∧
      BZcUniform Q e o k r G ∧ BZcLate Q e o k r G ∧
      (∀ m, rc_count Q e o m → ¬ SameRow Q m o →
        ∃ t b, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ rc_count Q e o b ∧
          ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
            CongruentCount Q e o t n e → BZcMoment Q e o m r n G) ∧
      (∀ t n c, rc_count Q e o t → rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →
        BSpAvoid Q e o r n → BFsInside Q e o t n → BLWeight Q e o G n c →
          BZcMiddle Q e o t n c G ∧ BZcMiddle Q e o t n c (BSpRough Q e o r G)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZcTest Q e o k r G G) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZcTest Q e o k r G (BSpRough Q e o r G))

theorem bzc_core (w : rw_marked Q e o f M D P) : BZcCore Q e o := by
  intro A B h hA hB mask nh i G path k g hk nk hg ng
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨r,hr,nr,skip,all⟩ := bzc_uniform w hA hB mask path nh hg ng hk
  exact ⟨r,hr,nr,skip,all,bzc_failure w data hk hr nr all,
    fun _ => bzc_moment w hA hB mask path nh hr nr,
    fun _ _ _ ht => bzc_compare w data unit ht hr nr,
    bzc_tests w hA hB mask path nh hk nk hr nr all⟩

#print axioms BZcCore
#print axioms bzc_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
