import BYyTogether
import BYySeparate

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

def BYyJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i j k F R, BCuList Q e o A B i F → BCuList Q e o A B j R → IntrinsicSum Q i j k →
      ∃ q J, BCuList Q e o A B q J ∧ (∀ x y, J x y ↔ F x y ∧ R x y) ∧
          (SameRow Q q o ↔ ∀ x y, F x y → ¬ R x y) ∧
          BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
            ∀ G g H, BORepeat Q e o (BUCoeff Q e o A B h) k G → am_mul Q e o p h g →
              BORepeat Q e o (BUCoeff Q e o A B g) k H →
              BYyCopies Q e o A B p k (fun _ _ => False) G H k ∧
              BYyCopies Q e o A B p k F G H j ∧ BYyCopies Q e o A B p k R G H i ∧
              BYyCopies Q e o A B p k (fun x y => F x y ∨ R x y) G H q ∧
              BYyFour Q e o A B p k F R G H q ∧
              (∀ δ, BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H p δ ↔ SameRow Q δ q) ∧
              (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ↔ SameRow Q q o))) ∧
    ∀ k G, BORepeat Q e o (BUCoeff Q e o A B h) k G →
      (BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
          ∀ F c r, BARead Q e o A B p F c r →
            (BYySmall Q e o (BMvRead Q e o A B p k F G) ↔ BOFades Q e o (BUCoeff Q e o A B h) k))) ∧
      (∀ p F c r, CountPrime Q e o p → BARead Q e o A B p F c r →
        ¬ BYyBounded Q e o (BMvRead Q e o A B p k F G)) ∧
      (∀ i F R, BCuList Q e o A B i F → BCuList Q e o A B i R →
        ¬ SameRow Q i o → IntrinsicSum Q i i k → (∀ x y, F x y → ¬ R x y) →
        BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
          BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ∧
          ¬ BYyHit Q e o A B p k (fun x y => F x y ∨ F x y) G ∧
          (BYySmall Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G) ↔
            BYySmall Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ F x y) G)) ∧
          ¬ BYyBounded Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G) ∧
          ¬ BYyBounded Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ F x y) G))) ∧
      (∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →
        ((BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔
          ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧
            ∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →
              ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
                BYyHit Q e o A B p k (fun x y => I x y ∨ J x y) G ∧
                BYySmall Q e o (BMvRead Q e o A B p k (fun x y => I x y ∨ J x y) G))) ∧
      ∀ p g H, CountPrime Q e o p → ¬ CountDvd Q e o p h → am_mul Q e o p h g →
        BORepeat Q e o (BUCoeff Q e o A B g) k H →
        ∀ i j F R, BCuList Q e o A B i F → BCuList Q e o A B j R → IntrinsicSum Q i j k →
        ∃ m, rc_count Q e o m ∧ BYyCopies Q e o A B p k (fun x y => F x y ∨ R x y) G H m ∧
        (∀ δ, BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H p δ ↔ SameRow Q δ m) ∧
        (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G → ∀ x y, F x y → ¬ R x y) ∧
        (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ↔ SameRow Q m o) ∧
        (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ↔ BYyBounded Q e o (BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H)) ∧
        (BYySmall Q e o (BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H) ↔
          BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ∨ BOFades Q e o (BUCoeff Q e o A B h) k) ∧
        (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G →
          (∀ n u v, rc_count Q e o n → ¬ SameRow Q n o →
            BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G n u → BOTotal Q e o H n v → SameRow Q u v) ∧
          (BYySmall Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G) ↔ BOFades Q e o (BUCoeff Q e o A B h) k))

theorem byy_joint (w : rw_marked Q e o f M D P) : BYyJoint Q e o := by
  intro A B h hA hB mask nh
  refine ⟨fun _ _ _ _ _ => byy_spectrum w hA hB mask nh,?_⟩
  intro k G path
  exact ⟨byy_range w hA hB mask nh path,fun _ _ _ _ => byy_peak w hA hB mask nh path,
    fun _ _ _ => byy_separate w hA hB mask nh path,
    fun _ _ => byy_together w hA hB mask nh path,
    fun _ _ _ hp keep ph right _ _ _ _ => byy_test w hA hB mask nh path hp keep ph right⟩

#print axioms BYyJoint
#print axioms byy_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
