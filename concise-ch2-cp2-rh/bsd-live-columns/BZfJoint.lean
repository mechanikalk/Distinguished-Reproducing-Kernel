import BZfRank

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

/-- Contrast the same list test on nonzero strides at arbitrary late
    moments and on the indispensable primes of the first crossings. -/
def BZfJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ r, rc_count Q e o r → ¬ SameRow Q r o →
    ∀ j l, rc_count Q e o j → rc_count Q e o l → IntrinsicSum Q j l i →
    (BUIndependent Q e o A B i ↔
      ∃ C D F R, BVPick Q e o A B j C F ∧ BVPick Q e o A B l D R ∧
        ∀ T U I J, BYySub Q e o A B j C F T I → BYySub Q e o A B l D R U J →
          BZfSeen Q e o A B i r (fun x y => I x y ∨ J x y) G) ∧
    (BUIndependent Q e o A B i ∧ ¬ BOFades Q e o (BUCoeff Q e o A B h) i ↔
      ∃ C D F R, BVPick Q e o A B j C F ∧ BVPick Q e o A B l D R ∧
        ∀ T U I J, BYySub Q e o A B j C F T I → BYySub Q e o A B l D R U J →
          ¬ BZfMute Q e o A B i r (fun x y => I x y ∨ J x y) G i)

theorem bzf_joint (w : rw_marked Q e o f M D P) : BZfJoint Q e o := by
  intro A B h hA hB mask nh i G path r hr nr j l hj hl sum
  exact ⟨bzf_rank w hA hB mask nh path hr nr hj hl sum,
    bzf_obstruction w hA hB mask nh path hr nr hj hl sum⟩

#print axioms BZfJoint
#print axioms bzf_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
