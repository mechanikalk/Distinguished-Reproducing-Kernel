import BYyRank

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

/-- A direct test on the original row, with no prime omitted from
    the coefficients and no growth premise. -/
def BYyCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i j k G, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →
      BORepeat Q e o (BUCoeff Q e o A B h) k G →
      (BUIndependent Q e o A B k ↔
      ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧
        BYyChecks Q e o A B h i j k G C D F R) ∧
      (∀ C D F R, BVPick Q e o A B i C F → BVPick Q e o A B j D R →
        (BYyChecks Q e o A B h i j k G C D F R ↔ ∀ z, D z → ¬ C z)) ∧
      ∀ F R, BCuList Q e o A B i F → BCuList Q e o A B j R →
        (BYyFit Q e o A B h k (fun x y => F x y ∨ R x y) G ↔ ∀ x y, F x y → ¬ R x y)

theorem byy_core (w : rw_marked Q e o f M D P) : BYyCore Q e o := by
  intro A B h hA hB mask nh i j k G hi hj sum path
  exact ⟨byy_rank w hA hB mask nh path hi hj sum,
    fun _ _ _ _ first second => byy_checks w hA hB mask nh path first second sum,
    fun _ _ first second => byy_match w hA hB mask nh path first second sum⟩

#print axioms BYyCore
#print axioms byy_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
