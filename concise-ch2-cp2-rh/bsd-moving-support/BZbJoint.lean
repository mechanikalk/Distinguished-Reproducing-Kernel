import BZbSame
import BZbOutside
import BZbJumpLow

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

/-- Keep the last weight, the complementary sums and every list
    comparison on one actual depth of the original coefficient. -/
def BZbJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ k G, BORepeat Q e o (BUCoeff Q e o A B h) k G →
    (BBGrowth Q e o G ∧ BBNegligible Q e o G ∧ BCrSmall Q e o G) ∧
    (∀ n, rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →
      ∃ a x s u y t v c d q, rc_count Q e o a ∧ IntrinsicSum Q a e n ∧
        BOTotal Q e o G n x ∧
        BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) n) o a s ∧
        IntrinsicSum Q x s u ∧ BOTotal Q e o (BODiv Q e o G) n y ∧
        BOScan Q e o (BLRest Q e o (BODiv Q e o G) (BLWeight Q e o (BODiv Q e o G)) n) o a t ∧
        IntrinsicSum Q y t v ∧ BLWeight Q e o G n c ∧ BLWeight Q e o (BODiv Q e o G) n d ∧
        BInPass Q e o (BLWeight Q e o (BODiv Q e o G)) n q ∧
        IntrinsicSum Q d q c ∧ IntrinsicSum Q u q v) ∧
    (∀ r, rc_count Q e o r →
      ∃ g, rc_count Q e o g ∧ ¬ SameRow Q g o ∧ ∀ n q,
        rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →
        BSpAvoid Q e o g n → BInPass Q e o (BLWeight Q e o (BODiv Q e o G)) n q →
        Within Q e o e q ∧ (CountPrime Q e o n → SameRow Q q e) ∧
        (¬ CountPrime Q e o n → ∀ l, IntrinsicSum Q e r l → Within Q e o l q)) ∧
    (∀ r, rc_count Q e o r → ¬ SameRow Q r o →
      (BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZbWindow Q e o r G) ∧
      ∀ g, rc_count Q e o g →
        (BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZbEvery Q e o G r g) ∧
        (BOFades Q e o (BUCoeff Q e o A B h) k ↔ BZbSome Q e o G r g)) ∧
    (∀ m n r t s, BZbLeast Q e o m n r t G → BZbLeast Q e o m n r s G → SameRow Q t s) ∧
    (∀ r F, BZbMarks Q e o A B h r F G →
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r →
      ∃ c d, BARead Q e o A B p F c d ∧
        (∀ x, BLWeight Q e o G p x → SameRow Q x c) ∧
        ∀ a s u z t, rc_count Q e o a → IntrinsicSum Q a e p →
          BOTotal Q e o G p u →
          BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) p) o a s →
          BOTotal Q e o (BLIndex Q) p z → IntrinsicSum Q s c t → IntrinsicSum Q u t z) ∧
    (∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →
      (BUIndependent Q e o A B k ↔
      ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧
        ∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →
          ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
            BZbMarks Q e o A B h r (fun x y => I x y ∨ J x y) G ∧ BZbLate Q e o r G)) ∧
    (∀ i j C H' F R, BVPick Q e o A B i C F → BVPick Q e o A B j H' R →
      ¬ SameRow Q j o → IntrinsicSum Q i j k →
      ¬ ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      ∀ U J, BYySub Q e o A B j H' R U J →
        BZbMarks Q e o A B h r (fun x y => F x y ∨ J x y) G)

theorem bzb_joint (w : rw_marked Q e o f M D P) : BZbJoint Q e o := by
  intro A B h hA hB mask nh k G path
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have same := bfs_thin w src path
  refine ⟨bzb_nonunit w hA hB mask path nh,
    fun _ => bzb_jump w hA hB mask path,fun _ => bzb_jump_low w hA hB mask path nh,
    ?_,fun _ _ _ _ _ => bzb_unique w,
    fun _ _ => bzb_same w hA hB mask path,
    fun _ _ => bzb_together w hA hB mask nh path,
    fun _ _ _ _ _ _ => bzb_no_common w hA hB mask nh path⟩
  intro r hr nr
  refine ⟨bzb_window w hA hB mask path nh hr nr,?_⟩
  intro g hg
  have uniform := bzb_uniform w hA hB mask path nh hr nr hg
  have out := bzb_outside w data hr hg uniform
  exact ⟨same.trans out.1,same.trans out.2⟩

#print axioms BZbJoint
#print axioms bzb_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
