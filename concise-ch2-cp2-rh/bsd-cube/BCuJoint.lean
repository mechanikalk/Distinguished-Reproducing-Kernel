import BCuOutput
import BCuSwap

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

/-- All depths use the same set of corners and the same omissions. -/
def BCuJoint (Q : X → X → Prop) (e o A B h s : X) (C : X → Prop) (F : X → X → Prop) : Prop :=
  ∀ q, IntrinsicSum Q e e q →
    ∃ G i n, BCuCorners Q e o A B s C F G ∧ BCuList Q e o A B i G ∧
      IntrinsicSum Q i e n ∧ rpow_at Q e o q s n ∧
      (∀ a b, F a b → G a b) ∧
      (∀ a b, G a b → BUPoint Q e o A B a b ∧ C a ∧ BCuMember Q e o A B s C a b) ∧
      BCuOutput Q e o A B h n G

theorem bcu_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pick : BVPick Q e o A B s C F) : BCuJoint Q e o A B h s C F := by
  intro q two
  obtain ⟨G,i,n,corners,path,ie,pow⟩ := bcu_count w hA hB mask nh two pick
  obtain ⟨sub,inside⟩ := bcu_inside w corners
  exact ⟨G,i,n,corners,path,ie,pow,sub,
    fun a b hit => ⟨bcu_points w path a b hit,inside a b hit,bcu_swap w corners a b hit⟩,
    bcu_output w hA hB mask nh path ie⟩

#print axioms BCuJoint
#print axioms bcu_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
