import BYzMeet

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

/-- Both omission tests and the common cutoff over successful lists
    refer to the same equation, mask, depth and original scan. -/
def BYzJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ B h, Whole Q e o B → BUMask Q e o o B h → ¬ SameRow Q h o →
    ∀ k G, BORepeat Q e o (BUCoeff Q e o o B h) k G →
    (BOFades Q e o (BUCoeff Q e o o B h) k ↔ BYzOne Q e o B h k) ∧
    (BOFades Q e o (BUCoeff Q e o o B h) k ↔ BYzAll Q e o B h k) ∧
    ∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →
      ((BUIndependent Q e o o B k ∧ BOFades Q e o (BUCoeff Q e o o B h) k) ↔
      (∃ C D F R, BVPick Q e o o B i C F ∧ BVPick Q e o o B j D R ∧
        BYyChecks Q e o o B h i j k G C D F R) ∧ BYzMarks Q e o B h k G)

theorem byz_joint (w : rw_marked Q e o f M D P) : BYzJoint Q e o := by
  intro B h hB mask nh k G path
  obtain ⟨one,all⟩ := byz_tests w hB mask nh path
  exact ⟨one,all,fun _ _ hi hj sum => byz_meet w hB mask nh path hi hj sum⟩

#print axioms BYzJoint
#print axioms byz_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
