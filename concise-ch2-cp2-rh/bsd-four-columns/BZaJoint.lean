import BZaEdge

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

/-- One equation and depth, one forced prime through each late endpoint.
    The first comparison has a common cutoff for all successful marks.
    The second fixes the prime before either list is inspected. -/
def BZaJoint (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ n p q, BZaLast Q e o n p → BZaLast Q e o n q → SameRow Q p q) ∧
  (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
    ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → Within Q e o b n →
      (∃ p, BZaLast Q e o n p) ∧ ∀ p, BZaLast Q e o n p → ¬ CountDvd Q e o p t) ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ k G, BORepeat Q e o (BUCoeff Q e o A B h) k G →
    (BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZaOne Q e o A B h k) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZaAll Q e o A B h k) ∧
    ∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →
      ((BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔
        (∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧
          BYyChecks Q e o A B h i j k G C D F R) ∧ BZaMarks Q e o A B h k G) ∧
      ((BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔
      ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧
        ∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →
          BZaEdge Q e o A B h k (fun x y => I x y ∨ J x y) G)

theorem bza_joint (w : rw_marked Q e o f M D P) : BZaJoint Q e o := by
  refine ⟨fun _ _ _ l r => bza_last_unique w l r,fun _ ht nt => bza_eventually w ht nt,?_⟩
  intro A B h hA hB mask nh k G path
  obtain ⟨one,all⟩ := bza_tests w hA hB mask nh path
  exact ⟨one,all,fun _ _ hi hj sum =>
    ⟨bza_meet w hA hB mask nh path hi hj sum,bza_locked w hA hB mask nh path hi hj sum⟩⟩

#print axioms BZaJoint
#print axioms bza_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
