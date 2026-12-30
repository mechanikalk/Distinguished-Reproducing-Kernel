import BSgRank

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

/-- Test a single reading in two ways. Only the original curve is used. -/
def BSgClaim (Q : X → X → Prop) (e o n t A B h : X) : Prop :=
  ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
    (BSgRealize Q e o A B n t G ↔ BOThin Q e o G)

theorem bsg_claim (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (reach : BInReach Q e o A B n t) :
    BUClaim Q e o A B h ↔ BSgClaim Q e o n t A B h := by
  have src := bu_reading w hA hB mask
  have data := src.1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => data.2.2 x x _ _ hx nx am_refl
  constructor
  · intro eq j G path
    exact (bsg_rank w hA hB mask nh path reach).symm.trans
      ((eq j (bo_layer w data path).1).trans (bo_replace w data data same path am_refl))
  intro eq j hj
  obtain ⟨G,path⟩ := src.2.2.1 j hj
  exact (bsg_rank w hA hB mask nh path reach).trans
    ((eq j G path).trans (bo_replace w data data same path am_refl).symm)

theorem bsg_bridge (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BSgClaim Q e o n t A B h := by
  have all : ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
        (BUClaim Q e o A B h ↔ BSgClaim Q e o n t A B h) :=
    fun _ _ hA hB _ mask nh => bsg_claim w hA hB mask nh
      (bmo_reach w two prime hA hB mask nh pow nt)
  exact ⟨fun claim A B hA hB h mask nh => (all A B hA hB h mask nh).mp (claim A B hA hB h mask nh),
    fun test A B hA hB h mask nh => (all A B hA hB h mask nh).mpr (test A B hA hB h mask nh)⟩

#print axioms BSgClaim
#print axioms bsg_claim
#print axioms bsg_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
